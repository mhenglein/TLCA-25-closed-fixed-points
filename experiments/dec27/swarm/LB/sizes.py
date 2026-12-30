"""Count nodes and applications independently, without walking a guarded tree."""
import install_v2 as s
def counts(t):
    if isinstance(t,int): return 1,0
    return add((1,int(len(t)==2)),*(counts(a) for a in t))
def add(*args):return tuple(map(sum,zip(*args)))
def times(n,p):return tuple(n*x for x in p)
def fragment(t):
    n,a=counts(t)
    # A finite unary/binary tree has a+1 leaves. tr replaces each leaf
    # by x pi pi and adds two binders per original binary node.
    tn,ta=n+8*(a+1)+2*a, a+2*(a+1)
    return tn+10*ta,3*ta
def prot(p):return p[0]+2*p[1],3*p[1]
def main():
    k,u,w=s.controls()
    frame=counts(s.frame())
    v=add(frame,(-6,0),times(3,fragment(u)),times(3,fragment(w)))
    # old input as one variable. First key occurrence inside the packet.
    K=counts(k)
    vk=add(v,K,(-1,0))
    D=add((5+4+1+2*4,4+2),prot(K),prot(vk),(2,1))
    # lambda, five supplies, head x, M, x, D, I, x x
    b=add((1+5+1+4+1+2+3,6),D)
    p=add((1,1),times(2,b))
    h=add((2+3+9+1,3+3),v,p)
    print('K, V(c,x), half, P, Hrow',K,v,b,p,h)
    assert (b[0],p[0],h[0])==(434673017,869346035,1177832701)
if __name__=='__main__':main()
