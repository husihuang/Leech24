"""Dyadic lift sign tests. No imports from other verifiers."""
from fractions import Fraction as R
from functools import cache
from itertools import product
from math import comb


if not __debug__:
    raise RuntimeError("Keep assertions enabled")

@cache
def K(n,b,j):
    return sum((-1)**i*comb(b,i)*comb(n-b,j-i) for i in range(j+1))
def weight_bounds(k,a):
    B=1<<a
    weights=list(range(8,k-7,2))
    A={0:1,k:1}
    if len(weights)==0:
        if B==2:yield A,comb(k,2)
        return
    for t in range((B-2)//2+1) if len(weights)>2 else (0,):
        if k==16:A[8]=B-2
        elif k==18:A[8]=A[10]=(B-2)//2
        elif k==20:A[8]=A[12]=t;A[10]=B-2-2*t
        elif k==22:A[8]=A[14]=t;A[10]=A[12]=(B-2)//2-t
        else:raise Exception
        assert sum(A.values())==B
        for j in range(2,k+1,2):
            v=sum(u*K(k,w,j) for w,u in A.items())
            if v<0 or v%B:break
            if j==2:pairs=v//B
        else:yield A.copy(),pairs
def G(a):return sum((7>>i)+1 for i in range(a))
def bmax(k,a,p):
    return max(b for b in range(1,k+1) if comb(b,2)<=p and k-b>=G(a-1))


def distances_in_quotient(m,delta):
    # Differences have weights in [delta-2,2]. Translate the first
    # point to zero; further points then come from a small graph.
    V=set(i for i in range(1,1<<m) if delta-2<=i.bit_count()<=2)
    def size(pool):
        best=0
        while len(pool)>best:
            a=pool.pop()
            rest={b for b in pool if delta-2<=(a^b).bit_count()<=2}
            best=max(best,1+size(rest))
        return best
    return 1+size(V)


def signs():
    # Tied +/- halves. Work with both possible lift parities, including
    # singleton and two-coordinate degeneracies.
    for m in range(1,8):
        for parity in (0,1):
            F=[s for s in product((-1,1),repeat=m) if s.count(-1)%2==parity]
            assert len(F)==1<<(m-1)
            for j in range(m):
                assert sum(s[j] for s in F)==(0 if m>=2 else (-1)**parity)
                for i in range(j):
                    assert sum(s[j]*s[i] for s in F)==(0 if m>=3 else 2*(-1)**parity)
    print('Sign moments for all m=1..7 and both parities passed')


def residual():
    # Independent weight distributions for the codes supported in W.
    # W is in the code, so weights are symmetric about k/2.
    D=R(149,200)
    E=R(37,200)
    worst=(R(0),())
    leftover=set()
    gap=None
    for k in range(8,24,2):
        feasible=[]
        for a in range(max(1,k-13),13):
            summaries=list(weight_bounds(k,a))
            if not summaries:continue
            b=max(bmax(k,a,p) for A,p in summaries)
            feasible.append((a,b))
            for A,p in summaries:
                if k==20:assert a==7 and 8*p==A[8]-55 and p<=1
                if k==22:assert a==9 and 16*p==A[8]-129 and p<=1
            for d in range(10,13):
                rank=24-k-d+a
                if rank<0 or (d==10 and rank==0):continue
                assert 24-k>=rank
                for m in range(rank+1):
                    if m==0:
                        # For each shift parity use a legal representative
                        # or all single unit changes of quarter positions.
                        B=min(R(7*k,64),(k+b*D)/16)
                        alt=1+D/k+(1-R(8,k))*B
                        assert B<2 and alt<2
                        worst=max(worst,(max(B,alt),(k,a,b)))
                    elif m==1:
                        if k<16:
                            assert R(k+4,16)<R(8,7)
                        else:
                            # 16 times the cross term is <=3 sqrt(b/2).
                            rem=32-(k+4+b*D+(4-b)*E)
                            assert rem>0 and rem*rem>R(9*b,2)
                            # Check the spare margin 1.14 or more.
                            assert rem>R(114,100) and (rem-R(114,100))**2>=R(9*b,2)
                            gap=rem*rem-R(9*b,2) if gap is None else min(gap,rem*rem-R(9*b,2))
                    else:
                        if k+4*m+max(b,8 if m==2 else 4)*D<32:continue
                        leftover.add((k,m))
                        delta=8-k//2
                        q=rank-m
                        n=24-k-m
                        if delta>=3:
                            size=distances_in_quotient(m,delta)
                            if n>(2**q-1)*size:continue
                            # If two in one block differ by weight two,
                            # we have two minimum representatives. With
                            # no such pair each block is strictly smaller.
                            assert n>(2**q-1)*(1 if delta==4 else 2)
                            diff=4
                        else:
                            assert q==0 and delta==2 and n>0
                            diff=2
                        possible=list(range(8-diff,k-8+diff+1,2))
                        assert possible and m>=3
                        for e in possible:
                            assert k+4*m+max(e,k-e,4)*D<32
        print('k, (dimension,max multiplicity) from weight enumerators',k,feasible)
        assert feasible=={8:[(1,8)],10:[(1,10)],12:[(1,12)],14:[(1,14)],
           16:[(3,4),(4,2),(5,1)],18:[(5,3)],20:[(7,2)],22:[(9,2)]}[k]
    assert leftover=={(8,5),(8,6),(8,7),(10,4),(10,5),(12,3)}
    print('Residual quotient maxima',
          [(k,m,distances_in_quotient(m,8-k//2)) for k,m in sorted(leftover) if k<12])
    assert worst==(R(3149,1600),(22,9,2)) and gap==R(20349,2500)
    print('m=0 max, m=1 min gap after squaring',worst,gap)


def correlated():
    # A concrete torus extension satisfying the index and ordinary minimum
    # hypotheses. It deliberately does not obey Q[x]>=2 for Q=I.
    base=0b101011100011
    words=[]
    for t in range(4096):
        c=0
        for i in range(12):
            if t>>i&1:c^=base<<i
        words.append(c+((c.bit_count()%2)<<23))
    assert len(set(words))==4096
    assert set(c.bit_count() for c in words)=={0,8,12,16,24}
    assert all((a&b).bit_count()%2==0 for a in words for b in (words[1<<j] for j in range(12)))
    W=((1<<24)-1)^words[1]
    assert W.bit_count()==16 and W in words
    l=next(i for i in range(24) if W>>i&1)
    i=next(t for t in range(24) if not W>>t&1)
    # Gamma contains all c/2+z with sum z congruent to c_l.
    # g=1_W/4+e_i/2, thus 2g=1_W/2+e_i belongs to Gamma.
    assert W>>l&1 and not (W>>i&1)
    assert min((((c&~W)^(1<<i))).bit_count() for c in words)==1
    S=[c for c in words if c&W==c]
    assert len(S)==32
    A=[]
    for c in S:
        sign=[]
        for bit in (0,1):
            # On W use the nearest representative, subtract c.
            # An extra unit shift changes the outside sign.
            if (c.bit_count()+bit-(c>>l&1))%2==0:
                sign.append((-1)**bit)
        assert len(sign)==1
        A.append(((-1)**(c>>l&1),sign[0]))
    assert sum(a for a,b in A)==sum(b for a,b in A)==0
    assert all(a*b==1 for a,b in A)
    print('Correlated-sign example W (hex), l,i (0-based), mixed moment',hex(W),l,i,R(1,8))


def moments():
    # Calculate the coefficients of (sum_i chi_i)^r by multiplying out,
    # keeping the size of the subset that survives after parity reduction.
    coeff={0:1}
    for r in range(1,5):
        coeff={k:k*coeff.get(k-1,0)+(24-k)*coeff.get(k+1,0)
               for k in range(r%2,r+1,2)}
        if r==2:assert coeff=={0:24,2:2}
    assert coeff=={0:1680,2:272,4:24}
    # Griesmer deletion for multiplicities before and after restriction.
    for d in (9,10):
        excess=13-d
        for q in range(1,excess+2):
            assert G(d-q)>24-q-excess-1
    assert all((v*v//4)*2<=3*(v-1) for v in range(2,6))
    assert (8-R(735,1000))**2>48*R(9,16)
    # Bound B_4 using positivity on the ordinary code, then bound the
    # number of weight-7 words on the affine code.
    assert all((24-2*t)**2*((24-2*t)**2-64)<=0 for t in (8,10,12,14,16))
    assert [(s*s-4)*(s*s-36) for s in (2,6,10)]==[0,0,6144]
    for d in range(10,13):
        for b2 in range(277):
            budget=2*(24**4-64*24**2)//(1<<d)-144-144*b2
            if budget<0:continue
            b4=budget//24
            assert (1<<d)*(864-192*b2-24*b4)>=24*2*6144
    # Direct norms of the correction vectors for wrong lift parity.
    for j in (1,3,5,7):
        v=[R(-3,8)]*j+[R(1,8)]*(24-j)
        shifts=[tuple(x+int(t==i) for t,x in enumerate(v)) for i in range(j)]
        b=tuple(sum(z)/j for z in zip(*shifts))
        y=sum(x*x for x in shifts[0])
        assert y==R(3+j,8)+R(1,4)
        if j in (3,5):assert y+R(3,4)*sum(x*x for x in b)+R(251,200*j)<2
        if j==1:assert y<R(8,7)
        if j==7:
            for p,num,minh in ((v,2,R(3,4)),(b,4,R(1,2)-R(251,1400))):
                h=sum(x*x for x in p)
                inter=[p[0]**2*t+2*p[0]*p[-1]*(7-t)+p[-1]**2*(10+t)
                       for t in range(4)]
                assert minh>0 and R(9,16)*(h*h+(num-1)*max(x*x for x in inter)) < num*minh**2
    print('Both parities, eighth-order moments and corrected Gram bounds checked.')


if __name__=='__main__':
    signs()
    residual()
    correlated()
    moments()
