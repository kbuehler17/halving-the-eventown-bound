# Max, 2026-12-19. Test of the coset formula for Sylow 2-subgroups of S_n.
# n = b_1 + ... + b_s (distinct powers of 2), P = product of Sylow 2-subgroups on blocks B_1..B_s.
# Claim: for every g in S_n,  sum over u in P g with all cycles odd of 2^(number of cycles of u)
#        = |P| * det(S + N) / (b_1 ... b_s),  S = diag(b_i),  N_ij = |B_i  cap  g(B_j)|,
# and det(S + N) > 0, so every coset contains an element of odd order.
import sys, random, itertools
from fractions import Fraction
def mul(p,q): return tuple(p[i] for i in q)            # (p*q)(i) = p(q(i))
def sylow_block(pts):
    """generators of a Sylow 2-subgroup of Sym(pts), len(pts) a power of 2"""
    gens=[]; b=len(pts); h=1
    while h<b:
        for start in range(0,b,2*h):
            gens.append([(pts[start+i],pts[start+h+i]) for i in range(h)])   # swap two adjacent sub-blocks
        h*=2
    return gens
def closure(gens,n):
    e=tuple(range(n)); G={e}; fr=[e]
    while fr:
        nf=[]
        for g in fr:
            for s in gens:
                h=mul(s,g)
                if h not in G: G.add(h); nf.append(h)
        fr=nf
    return G
def weight(u):
    seen=[False]*len(u); c=0
    for i in range(len(u)):
        if not seen[i]:
            l=0;j=i
            while not seen[j]: seen[j]=True;j=u[j];l+=1
            if l%2==0: return 0
            c+=1
    return 2**c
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
def run(n,ntest,rng,exhaustive=False):
    bs=[1<<k for k in range(n.bit_length()) if n>>k&1][::-1]
    blocks=[];st=0
    for b in bs: blocks.append(list(range(st,st+b))); st+=b
    gens=[]
    for B in blocks:
        for sw in sylow_block(B):
            p=list(range(n))
            for a,b in sw: p[a],p[b]=b,a
            gens.append(tuple(p))
    P=closure(gens,n) if gens else {tuple(range(n))}
    assert len(P)==2**(n-len(bs)), (len(P),n)
    blk=[0]*n
    for i,B in enumerate(blocks):
        for x in B: blk[x]=i
    prod=1
    for b in bs: prod*=b
    S=len(bs); bad=0; mind=None; zero=0; tests=0
    it = itertools.permutations(range(n)) if exhaustive else (tuple(rng.sample(range(n),n)) for _ in range(ntest))
    for g in it:
        tests+=1
        N=[[0]*S for _ in range(S)]
        for j in range(n): N[blk[g[j]]][blk[j]]+=1         # point j in B_j', image g(j) in B_i
        M=[[N[i][j]+(bs[i] if i==j else 0) for j in range(S)] for i in range(S)]
        d=det(M); rhs=Fraction(len(P))*d/prod
        lhs=sum(weight(mul(x,g)) for x in P)
        if lhs!=rhs: bad+=1
        if lhs==0: zero+=1
        mind=d if mind is None else min(mind,d)
    print("n=%d blocks %s |P|=%d: %s %d elements g, formula violated %d times, cosets without odd-order element %d, smallest det(S+N) = %s"%(n,bs,len(P),"all" if exhaustive else "random",tests,bad,zero,mind),flush=True)
rng=random.Random(7)
for n in (3,4,5,6,7,8): run(n,0,rng,exhaustive=True)
for n,k in ((9,400),(10,300),(11,300),(12,60),(13,60),(14,30),(15,30)): run(n,k,rng)
