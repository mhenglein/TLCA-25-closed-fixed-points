"""Rank tests on actual lambda terms, deterministic and bounded. Python 3.12."""
import json
from itertools import product
from trace import Machine, lam, app, expose, I, K, OMEGA


def words(n, top):
    """All positive vertex counts n and allowed single-segment edge kinds."""
    for slots in product(range(top+1), repeat=n):
        edges = [('i','r') if a == b+1 else ('i',) for a, b in zip(slots, slots[1:])]
        for kinds in product(*edges):
            yield slots, kinds


def gate(slots, kinds, bottom, payload, label, body):
    # Group consecutive result edges. Clear unused lower frames in a group
    # before issuing the lookup which starts the next group.
    cuts = [0] + [j+1 for j,k in enumerate(kinds) if k == 'i'] + [len(slots)]
    code, args = None, None
    names = []
    for i in reversed(range(len(cuts)-1)):
        first, last = slots[cuts[i]], slots[cuts[i+1]-1]
        binders = [f'row{i}_{k}' for k in range(first, bottom-1, -1)]
        names[:0] = binders[:first-last+1]
        term = body if code is None else app(binders[first-last], *args)
        args = [I] * len(binders)
        args[first-last] = payload if code is None else code
        code = lam(' '.join(binders), term)
    return app('h', label, lam('launch',app('launch',*args)),code), names


def pulse_test():
    cases = paths = arrows = saturations = 0
    max_span = max_defect = 0
    for n in range(1,5):
        for slots, kinds in words(n,3):
            for bottom in range(min(slots)+1):
                cases += 1
                def wrap(t):
                    return gate(slots, kinds, bottom, OMEGA, K, t)[0]
                standalone, names = gate(slots, kinds, bottom, OMEGA, K, 'end')
                assert expose(app(lam('h', standalone), K, *([I]*bottom))) == ('end', [I]*bottom)
                half = lam('d h', wrap(app(wrap(lam('user',wrap('user'))), app('d','d','h'))))
                run = Machine(app(half,half,K,*([I]*bottom)), stop=6)
                # First pulse at each activation, not a pulse assigned afterwards
                # to a level by its rank. Locate through that actual h lookup.
                durations = []
                for j,(d,h) in enumerate(zip(run.sites('d'), run.sites('h'),strict=True)):
                    assert run.bindings[d].rank == j
                    assert run.bindings[h].rank == j+1
                    if j:
                        assert run.sites('d')[j-1] in run.bindings[d].frame.insert
                    use = run.bindings[h].uses[0]
                    tag = run.events[use][3].pop
                    assert h in run.bindings[tag].frame.insert
                    second = tag+1
                    assert tag in run.bindings[second].frame.result
                    assert run.events[second+1][:3] == ('use', bottom+1, second)
                    launch = second+2
                    assert second in run.bindings[launch].frame.result
                    assert run.bindings[launch].name == 'launch'
                    hit = run.bindings[launch].uses[0]
                    start = hit+1
                    assert launch in run.bindings[start].frame.insert
                    ids = [next(v for v in run.sites(key) if v >= start) for key in names]
                    assert ids[0] == start
                    assert all(ids[z] < ids[z+1] for z in range(n-1))
                    for idx,(v,k) in enumerate(zip(ids,slots,strict=True)):
                        b = run.bindings[v]
                        assert run.events[v][1] == k+1 and run.events[b.frame.push][1] == k
                        assert b.rank == j+5+idx
                        max_span = max(max_span,v-b.frame.push+1)
                        if idx:
                            assert ids[idx-1] in (b.frame.insert if kinds[idx-1]=='i' else b.frame.result)
                            arrows += 1
                    assert run.opened(ids[-1],None,None) == OMEGA
                    assert not run.bindings[ids[-1]].uses
                    slack = run.bindings[ids[-1]].rank-run.bindings[ids[0]].rank-(n-1)
                    assert slack == 0
                    max_defect = max(max_defect,slack)
                    durations.append([z-run.bindings[z].frame.push+1 for z in ids])
                    paths += 1
                assert all(t==durations[0] for t in durations)
                saturations += 1
    return dict(cases=cases,raw_gate_head_checks=saturations,activated_paths=paths,
                edges=arrows,max_duration=max_span,max_defect=max_defect)


def loop_test():
    # C007's literal generator, always inactive in the two runs.
    sk = lam('x y z',app('x','z',app('y','z')))
    kk = lam('u v','u')
    comb = lam('u c s',app('s',app('c',sk),app('c',kk),app('c',I),
                 app('u','u',lam('a',app('u','u',lam('b',app('c',app('a','b')))))),
                 app('u','u',I),app('u','u')))
    inert = app(OMEGA,app(comb,comb))
    args = ['a','b','c','user']
    halves = [lam(' '.join(args),app(args[i],*args)) for i in [2,1,0]]
    count = 180
    u,v = (Machine(app(halves[i],*halves,inert),stop=count) for i in range(2))
    assert [e[:2] for e in u.events] == [e[:2] for e in v.events]
    assert list(u.bindings) == list(v.bindings)
    assert len(v.bindings)==count*4
    for z,key in enumerate(args):
        expected = (halves+[inert])[z]
        for j,(p,q) in enumerate(zip(u.sites(key),v.sites(key),strict=True)):
            assert p == q
            assert u.opened(p,None,None) == v.opened(q,None,None) == expected
            assert u.bindings[p].frame.push == v.bindings[q].frame.push
            assert p-u.bindings[p].frame.push+1 == j+2+2*z
            assert u.bindings[p].rank == 2*j + (j%2) + z
            assert v.bindings[p].rank == 2*j + z
    def profile(m):
        src, dst = m.sites('b'),m.sites('a')
        return sum(src[i] in m.bindings[dst[i+1]].frame.insert for i in range(count-1))
    assert [profile(u),profile(v)] == [0,count-1]
    return dict(rounds=count,visits_each=len(u.events),equal_operands=len(v.bindings),
                max_rank_difference=1,b_to_next_a=[profile(u),profile(v)])


def opened_too_late():
    # Bind e, then enter a closed identity with an old closure on its stack.
    t = app(lam('e',app(lam('k','k'),app(lam('p','end'),'e'))),I)
    m = Machine(t)
    e,k,p = (m.sites(key)[0] for key in ('e','k','p'))
    assert m.bindings[k].uses[0] < m.bindings[p].frame.push
    assert m.opened(p,e,k) == 'X'
    return dict(consumer_lookup=m.bindings[k].uses[0],later_push=m.bindings[p].frame.push,
                opened_later_operand='earlier allocation')


def tracked(t):
    """Independent replay. 'region' is syntax color, not closeness at run time.
    A certified Omega stands for a divergent segment at which we choose the
    current top permanent push. 'discard' lambda displays are opened unused."""
    ev, deliveries, consumed, owner = [], [], {}, {}
    frames, env, inside, segment = [], {}, False, 0
    while len(ev)<50000:
        if t[0]=='region':
            _,t = t
            inside = True
        if t=='permanent':
            # The actual head Omega never consumes any pending frames.
            t,env,inside = frames[-1][1]
            frames,segment = [],segment+1
            continue
        i = len(ev)
        pending = tuple(p[0] for p in frames)
        header = (segment,inside,pending)
        if t=='end':
            assert not frames
            ev.append(('end',None,*header))
            return ev, deliveries, consumed, owner
        if isinstance(t,str):
            v = env[t]
            ev.append(('use',v,*header))
            if frames:
                deliveries.append((v,frames[-1][0],i,'i'))
            t,env,inside = owner[v]
        elif t[0]=='A':
            ev.append(('push',None,*header))
            frames.append((i,(t[2],env,inside)))
            t = t[1]
        elif not frames:
            assert t[1]=='discard'
            ev.append(('lambda',None,*header))
            t,segment = t[2],segment+1
        else:
            p,owner[i] = frames.pop()
            consumed[p]=i
            ev.append(('pop',t[1],*header))
            if frames:
                deliveries.append((i,frames[-1][0],i,'r'))
            env = {**env,t[1]:i}
            t = t[2]
    raise AssertionError('replay exhausted')


def projection_test():
    from trace import replace
    totals = dict(pairs=0,lost_pops=0,lost_result=0,lost_insertion=0,cross_segment=0,
                  recipient_is_witness=0,exterior_recipient=0)
    def check(left,right):
        a,edges,ends,_ = tracked(left)
        b,target,ends2,_ = tracked(right)
        removed = {p for p,e in enumerate(a) if e[:2]==('pop','red')}
        lost = removed | {p for p,q in ends.items() if q in removed}
        lost |= {p for p,e in enumerate(a) if e[0]=='use' and e[1] in removed}
        keep = [u for u in range(len(a)) if u not in lost]
        match = {p:q for q,p in enumerate(keep)}
        assert len(keep)==len(b)
        for u,v in match.items():
            kind,key,seg,color,stack = a[u]
            if kind=='use':
                key = match[key]
            assert (kind,key,seg,color,tuple(match[k] for k in stack))==b[v]
        assert {match[p]:match[q] for p,q in ends.items() if q not in removed}==ends2
        transported = [(match[u],match[p],match[w],kind) for u,p,w,kind in edges if u not in removed]
        assert transported==target
        for u,p,w,kind in edges:
            if u not in removed or p not in ends:
                continue
            d = ends[p]
            assert p<w<d and d in match and p in match
            v = next(i for i in range(w+1,d+1) if i in match)
            assert a[w][3] and a[v][3] and b[match[v]][3]
            assert a[v][2]==a[w][2] and match[p] in b[match[v]][4]
            totals['lost_result' if kind=='r' else 'lost_insertion'] += 1
            totals['cross_segment'] += a[u][2]!=a[d][2]
            totals['recipient_is_witness'] += d==v
            totals['exterior_recipient'] += not a[d][3]
        totals['pairs']+=1
        totals['lost_pops']+=len(removed)

    # All finite cases use expressions whose variable fillers reduce to I.
    # Keeping a dead Omega operand checks that no test demands normalization.
    basics = [I,'x',app(I,'x'),app(lam('ignore','x'),OMEGA)]
    samples = [I,'x','red',app('red','red'),app('x','red'),app('red','x'),
               app(lam('extra',app('extra','extra')),'red'),app(lam('ignore','x'),'red')]
    for body,val in product(samples,basics):
        before = app(lam('red',body),val)
        after = replace(body,'red',val)
        for repeat in (1,2,5):
            def ctx(y):
                base = I
                for _ in range(repeat):
                    base = app('f',base)
                return app(lam('f',app(base,'end')),('region',lam('x',y)))
            check(ctx(before),ctx(after))
        for opened in ('permanent','binder'):
            def go(t):
                return app('permanent',t) if opened=='permanent' else lam('discard',t)
            def enter(y):
                return app(('region',lam('x',y)),I)
            check(enter(app(lam('red',go(app(body,'end'))),val)),
                  enter(go(app(after,'end'))))
    assert all(v>0 for v in totals.values())
    return totals


if __name__=='__main__':
    print(json.dumps(dict(projection=projection_test(),paths=pulse_test(),loops=loop_test(),
                          failed_cut=opened_too_late()),sort_keys=True,indent=2))
