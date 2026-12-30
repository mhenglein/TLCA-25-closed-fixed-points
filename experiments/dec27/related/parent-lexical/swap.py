"""Private control for the two rotating supplies. Requires opposed.py and experiments/resolution."""
from opposed import field, bind, at, head, app, KEY, contract, positions, pair, reverse_step
from opposed import edit, single_path, intern, table, beta, numbered, erase
from heights import two, I

# At 'target' the old wrapper is l [k,x] at a de Bruijn distance 0.
# Use a test after internal operations on the other parts of the field only
# in the ordinary argument. In the control those parts are left alone.
def build(H=field(0,"x"),k=KEY):
    point=single_path(H)
    wrapper=point[:-3]
    assert at(H,wrapper)==(0,pair(k,"x"))
    # ((lambda v e. l(t v I)) a I) under l, with t outside H
    slot=app(bind("v e",(2,app("t","v",I))),"a",I)
    # First two letters of the new triple are b. The third is a.
    arg=bind("z g",pair(k,app("b","b","z",I)))
    D=bind("a b d",app(bind("t m",edit(H,wrapper,slot)),arg,I))
    return app(D,D,D,I),point,wrapper

def run(depth,H,k,late=False):
    x,point,wrapper=build(H,k)
    t=x
    l=numbered(x)
    trace=[]
    units=[0 if i==1 else 1 for i in range(point.count("1"))]*depth
    assert point.count("1")==4
    def fire(p):
        nonlocal t,l
        op,arg=at(t,p)
        assert two(op) or two(arg) or arg==I
        trace.append((p,op[0]))
        t=contract(t,p)
        l=beta(l,p)
    for count in range(depth):
        root=point*count
        assert at(t,root)==x
        for _ in range(5):
            fire(root+head(at(t,root)))
        red=root+wrapper
        if not late:
            for _ in range(2):
                fire(red+head(at(t,red)))
            loc=red+"1"
        else:
            loc=red+"00001"
        for _ in range(2):
            fire(loc+head(at(t,loc)))
        if late:
            for _ in range(2):
                fire(red+head(at(t,red)))
        assert at(t,root)==edit(H,point,x)
    assert t==erase(l)
    def back(target):
        u=point*depth+target
        w=units+[0]*target.count("1")
        seen=set()
        for p,m in reversed(trace):
            u,w=reverse_step(p,m,u,w)
            j=0
            for b in w:
                if b>1: seen.add((j,j+b))
                j+=b
            assert j==3*depth
        return u,seen
    return l,back

def controls(x,depth,back):
    # Every node, including application roots and inert I, returns to one
    # of the three D copies after the first step. Thereafter classes 1 and
    # 2 swap. Check this by projection of every individual target node.
    origins=("000","001","01")
    count=0
    for target,_ in positions(x):
        u,seen=back(target)
        source=target
        for j in reversed(range(depth)):
            c=next((i for i,p in enumerate(origins) if source.startswith(p)),3)
            z=3*j
            if c==2:
                source=origins[1]+source[len(origins[2]):]
            elif c<2:
                source=origins[2]+source[len(origins[c]):]
            else:
                source=origins[0]
            if j<depth-1 or c<3:
                # Keep only this field positive, as in the aligned test.
                cut={(max(i,z),min(h,z+3)) for i,h in seen}
                for s in (0,1):
                    assert ((z+s,z+s+2) in cut)==(s==int(c==2)),(depth,target,j,s,source,u,cut,seen)
        if any(target.startswith(p) for p in origins): assert u==source
        else: assert u.startswith(source)
        count+=1
    return count

def main():
    small=app("constant",bind("a",app("spine",("a",pair("key","x")),"end")),"terminal")
    for mode,c,k,lens in [("whole",field(0,"x"),KEY,[1,2,3,4,7]),("reduced",small,"key",[1,2,3,4,7,13,22])]:
        total=0
        for n in lens:
            table.clear()
            x,*_=build(c,k)
            l1,r1=run(n,c,k,False)
            l2,r2=run(n,c,k,True)
            assert l1==l2
            total+=controls(x,n,r2)
        print(mode,lens,total,"targets, every defined phase checked, labels agree")
if __name__=="__main__":
    main()
