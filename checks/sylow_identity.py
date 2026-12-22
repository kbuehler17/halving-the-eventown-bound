# Independent test of Max I9: sum over u in Pg with all cycles odd of 2^cyc(u) = |P| det(S+N)/prod b
import itertools, sys
from fractions import Fraction
def compose(a,b): return tuple(a[b[i]] for i in range(len(b)))  # a after b
def gen_group(gens,n):
    e=tuple(range(n)); G={e}; fr=[e]
    while fr:
        nf=[]
        for x in fr:
            for g in gens:
                y=compose(g,x)
                if y not in G: G.add(y); nf.append(y)
        fr=nf
    return G
def sylow_gens(off,b,n):
    # iterated wreath: swap halves, recursively
    gens=[]
    if b==1: return gens
    h=b//2; p=list(range(n))
    for i in range(h): p[off+i],p[off+h+i]=off+h+i,off+i
    gens.append(tuple(p))
    gens+=sylow_gens(off,h,n)
    return gens
def cycles(u):
    n=len(u); seen=[0]*n; L=[]
    for i in range(n):
        if not seen[i]:
            l=0;j=i
            while not seen[j]: seen[j]=1;j=u[j];l+=1
            L.append(l)
    return L
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return Fraction(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            for k in range(c,n): M[r][k]-=f*M[c][k]
    return d
for n in range(2,int(sys.argv[1])+1):
    bs=[1<<k for k in range(n.bit_length()) if n>>k&1][::-1]
    blocks=[];off=0;gens=[]
    for b in bs: blocks.append(set(range(off,off+b))); gens+=sylow_gens(off,b,n); off+=b
    P=gen_group(gens,n); assert len(P)==2**(n-bin(n).count('1'))
    seen=set(); bad=0; cos=0; minsum=None
    for g in itertools.permutations(range(n)):
        if g in seen: continue
        C=[compose(p,g) for p in P]; seen.update(C); cos+=1
        lhs=sum(2**len(cycles(u)) for u in C if all(l%2 for l in cycles(u)))
        N=[[len(blocks[i]&{g[x] for x in blocks[j]}) for j in range(len(bs))] for i in range(len(bs))]
        S=[[N[i][j]+(bs[i] if i==j else 0) for j in range(len(bs))] for i in range(len(bs))]
        prod=1
        for b in bs: prod*=b
        rhs=len(P)*det(S)/prod
        if lhs!=rhs: bad+=1
        minsum=lhs if minsum is None else min(minsum,lhs)
    print(n,"|P|",len(P),"cosets",cos,"mismatch",bad,"min lhs",minsum,flush=True)
