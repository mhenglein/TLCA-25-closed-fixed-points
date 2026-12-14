"""Make a deterministic standalone archive of the TLCA 25 LaTeX sources."""
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile, ZipInfo

paper = Path(__file__).resolve().parent
root = paper.parent
archive = root / "output/latex/TLCA-25-sources.zip"


def sources():
    files = [root / "LICENSE", paper / "README.md", paper / "package.py"]
    files.extend(paper.glob("*.tex"))
    buf = BytesIO()
    with ZipFile(buf, "w") as package:
        for path in sorted(files):
            entry = ZipInfo(path.relative_to(root).as_posix())
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            package.writestr(entry, path.read_bytes())
    return buf.getvalue()


if __name__ == "__main__":
    archive.parent.mkdir(parents=True, exist_ok=True)
    archive.write_bytes(sources())
    print(archive)
