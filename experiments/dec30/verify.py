#!/usr/bin/env python3
"""Check or read the public December 30 TLCA archive. Never execute archived inputs."""
import argparse
from collections import Counter, defaultdict
import csv
from functools import lru_cache
import hashlib
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
N = ROOT / "notes/2026-12-30-evidence"
R = ROOT / "results/dec30"
AREAS = (N, R, ROOT / "experiments/dec30", ROOT / "reviews/dec30")
TOP = ("notes", "experiments", "results", "reviews", "research", "formal")
REPO = "https://github.com/mhenglein/TLCA-25-closed-fixed-points"
CUTOFF = "2026-12-30T21:24:41Z"
CHECKSUMS = R / "SHA256SUMS"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def safe(name):
    rel = PurePosixPath(name)
    require(not rel.is_absolute() and ".." not in rel.parts and name == rel.as_posix()
            and "\\" not in name, "bad path " + name)
    p = ROOT / rel
    require(not p.is_symlink() and p.resolve() == p and
            any(p.is_relative_to(a) for a in AREAS), "outside archive " + name)
    return p


def table(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def manifest():
    expected = set()
    for line in CHECKSUMS.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        p = safe(name)
        require(p not in expected and p != CHECKSUMS, "duplicate checksum " + name)
        require(sha(p.read_bytes()) == digest, "file changed " + name)
        expected.add(p)
    actual = {p for a in AREAS for p in a.rglob("*")
              if p.is_file() and p != CHECKSUMS and "__pycache__" not in p.parts}
    require(actual == expected, f"extra or absent files {actual ^ expected}")
    return len(expected)


@lru_cache(maxsize=None)
def read_page(name):
    return safe(name).read_text(encoding="utf-8")


def body(row, kind):
    number = row[kind]
    key = kind + " " + number
    raw = read_page(row["page"])
    start = "<!-- begin " + key + " -->\n"
    end = "\n<!-- end " + key + " -->"
    require(raw.count(start) == raw.count(end) == 1, "bad boundaries " + key)
    text = raw.split(start, 1)[1].split(end, 1)[0]
    require(sha(text.encode()) == row["copy_sha256"], "changed text " + key)
    require(re.fullmatch("[0-9a-f]{64}", row["body_sha256"]), "missing source hash " + key)
    require(row["created"] <= row["updated"] <= CUTOFF, "invalid date " + key)
    return text


def discussions():
    issues, posts, by_issue, marked = {}, {}, defaultdict(list), {}
    ledgers = set()
    for r in table(N / "issues/issues.tsv"):
        n = r["issue"]
        require(n not in issues and r["url"] == f"{REPO}/issues/{n}", "bad issue " + n)
        require(r["state"] in {"open", "closed"}, "bad issue state " + n)
        issues[n] = (r, body(r, "issue"))
        ledgers.add(safe(r["ledger"]))
    for ledger in sorted(ledgers):
        for r in table(ledger):
            n, key = r["issue"], r["comment"]
            require(n in issues and key not in posts and ledger == safe(issues[n][0]["ledger"]),
                    "duplicate or misplaced comment " + key)
            require(r["url"] == f"{REPO}/issues/{n}#issuecomment-{key}", "bad URL " + key)
            require(r["fragment"] == "comment-" + key and
                    read_page(r["page"]).count('<a id="comment-' + key + '"></a>') == 1,
                    "bad anchor " + key)
            posts[key] = (r, body(r, "comment"))
            by_issue[n].append(key)
            if r["handoff"] != "-":
                marked[key] = r["handoff"]
    require(len(issues) == 190 and len(posts) == 5032, "wrong discussion totals")
    for n, (r, _) in issues.items():
        dates = [posts[k][0]["created"] for k in by_issue[n]]
        require(len(dates) == int(r["comments"]) and dates == sorted(dates), "timeline " + n)
    index = table(N / "posts.tsv")
    require(len(index) == len(marked) == 474 and set(marked) == {r["comment"] for r in index},
            "handoff membership")
    for r in index:
        key = r["comment"]
        require(all(posts[key][0][k] == v for k, v in r.items()), "bad cross-reference " + key)
        h = r["handoff"]
        require(marked[h] == h and safe(r["page"]) == N / "handoffs" / (h + ".md"),
                "handoff page " + key)
    require(len(set(marked.values())) == 163, "handoff count")
    pins = table(N / "release-checks.tsv")
    require(len({r["handoff"] for r in pins}) == 125 and
            Counter(r["kind"] for r in pins) == {"file": 21, "manifest": 107, "no test": 1}
            and sum(int(r["entries"]) for r in pins) == 2451, "digest totals")
    for r in pins:
        post, text = posts[r["handoff"]]
        require(post["url"] == r["url"], "wrong handoff URL")
        if r["kind"] == "no test":
            require(not r["digest"] and "NOT RUN" in text, "missing stop")
        else:
            require(re.fullmatch("[0-9a-f]{64}", r["digest"]) and r["digest"] in text,
                    "digest absent from public post " + r["handoff"])
    return issues, posts, by_issue


def file_catalog():
    revisions = {r["collection"]: r for r in table(R / "revisions.tsv")}
    refs = table(R / "refs.tsv")
    require(Counter(r["kind"] for r in refs) == {"heads": 7, "tags": 42}, "ref totals")
    require(len({(r["kind"], r["name"]) for r in refs}) == 49, "duplicate ref")
    known = {r["commit"] for r in refs}
    for r in refs:
        require(re.fullmatch("[0-9a-f]{40}", r["commit"]) and
                re.fullmatch("[0-9a-f]{40}", r["tree"]), "malformed revision")
    entries = {}
    counts = defaultdict(Counter)
    for name in ("files.tsv", "earlier.tsv"):
        for r in table(R / name):
            rev = revisions[r["collection"]]["commit"] if "collection" in r else r["commit"]
            parts = PurePosixPath(r["path"]).parts
            require(rev in known and parts[0] in TOP and ".." not in parts, r["path"])
            key = r["path"], r["blob"]
            require(key not in entries and re.fullmatch("[0-9a-f]{40}", r["blob"]) and
                    re.fullmatch("[0-9a-f]{64}", r["sha256"]) and int(r["bytes"]) >= 0,
                    "bad file record " + r["path"])
            entries[key] = (rev, r)
            counts[rev][parts[0]] += 1
    require(len(entries) == 5867, "file coverage")
    for rev in revisions.values():
        sizes = counts[rev["commit"]]
        require(sum(sizes.values()) == int(rev["files"]) and
                all(sizes[t] == int(rev[t]) for t in TOP), "revision totals")
    return entries, refs


def git_check(entries, refs):
    # All revisions must already be present. No network or checkout is needed.
    commits = {r["commit"]: r for r in refs}
    seen = set()
    for c, ref in commits.items():
        tree = subprocess.check_output(["git", "rev-parse", "--verify", c + "^{tree}"],
                                       cwd=ROOT, text=True).strip()
        require(tree == ref["tree"], "different tree " + c)
        out = subprocess.check_output(["git", "ls-tree", "-r", "-z", c, "--", *TOP], cwd=ROOT)
        items = out.decode().split("\0")[:-1]
        require(len(items) == int(ref["files"]), "file count " + c)
        for item in items:
            meta, name = item.split("\t", 1)
            mode, kind, oid = meta.split()
            key = name, oid
            require(key in entries and kind == "blob", "unlisted object " + name)
            rev, r = entries[key]
            if rev == c:
                require(mode == r["mode"], "mode " + name)
                seen.add(key)
    require(set(entries) == seen, "a file was not found at its recorded revision")
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as cat:
        try:
            for (name, oid), (_, r) in entries.items():
                cat.stdin.write(oid.encode() + b"\n")
                cat.stdin.flush()
                header = cat.stdout.readline().decode().split()
                require(header == [oid, "blob", r["bytes"]], "header " + name)
                data = cat.stdout.read(int(r["bytes"]))
                require(cat.stdout.read(1) == b"\n" and sha(data) == r["sha256"],
                        "blob mismatch " + name)
        finally:
            cat.stdin.close()
        require(cat.wait() == 0, "git cat-file failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git", action="store_true", help="also read all pinned Git objects")
    arg = parser.add_mutually_exclusive_group()
    arg.add_argument("--issue", metavar="NUMBER", help="print the complete archived timeline")
    arg.add_argument("--comment", metavar="ID", help="print one archived comment")
    arg.add_argument("--find", metavar="TEXT", help="find a phrase in issue titles and bodies")
    arg.add_argument("--file", metavar="PATH", help="find GitHub links by partial file name")
    args = parser.parse_args()
    size = manifest()
    issues, posts, by_issue = discussions()
    entries, refs = file_catalog()
    if args.git:
        git_check(entries, refs)
    print(f"PASS  {size} files and checksum list", file=sys.stderr)
    print("PASS  190 issue descriptions, 5032 comments, 163 handoff pages", file=sys.stderr)
    print("PASS  5867 file versions in 49 branch and tag records" +
          (" including Git object verification" if args.git else " (index only)"), file=sys.stderr)
    if args.issue is not None:
        if args.issue not in issues:
            parser.error("issue missing from snapshot")
        r, text = issues[args.issue]
        print("#" + args.issue, r["title"], r["url"], text, sep="\n")
        for key in by_issue[args.issue]:
            r, text = posts[key]
            print("\n" + r["created"], r["url"], text, sep="\n")
    elif args.comment is not None:
        if args.comment not in posts:
            parser.error("comment missing from snapshot")
        print(posts[args.comment][1])
    elif args.find is not None:
        target = args.find.casefold()
        for r, body_text in (*issues.values(), *posts.values()):
            text = " ".join((r.get("title", "") + " " + body_text).split())
            position = text.casefold().find(target)
            if position >= 0:
                print(r["url"], text[max(0, position-42):position+len(target)+90], sep="\t")
    elif args.file is not None:
        from urllib.parse import quote
        for (name, _), (c, row) in entries.items():
            if args.file.casefold() in name.casefold():
                print(row["sha256"], f"{REPO}/blob/{c}/{quote(name)}", sep="\t")


if __name__ == "__main__":
    main()
