"""Independent coordinate check of the thresholds for 4A6, 3A8 and A24.
No imports from other checkers. Do not use the Green function to solve for
a first outsider, its affine coefficients, or the moved center.
"""
from fractions import Fraction as Q
from itertools import product
from math import lcm,isqrt
from pathlib import Path
from collections import Counter
import json
import re

if not __debug__:raise SystemExit("Keep assertions enabled")
HERE=Path(__file__).resolve().parent
I=range(24)
N2={7:(Q(2923,147),Q(6035,294)),
    9:(Q(12947,486),Q(13163,486)),
    25:(Q(519467,3750),)*2}
T2={7:(Q(12,2923),Q(24,6035)),
    9:(Q(24,12947),Q(24,13163)),
    25:(Q(24,519467),)*2}
def dot(u,v):
    assert len(u)==len(v)
    return sum(a*b for a,b in zip(u,v))

def vector(A,v):return tuple(dot(row,v) for row in A)
def matrix(A,B):
    bt=list(zip(*B))
    return [vector(bt,row) for row in A]

def invert(A):
    n=len(A)
    L=range(n)
    assert all(len(row)==n for row in A)
    M=[list(map(Q,row))+[Q(i==j) for j in L] for i,row in enumerate(A)]
    for i in L:
        k=next(j for j in range(i,n) if M[j][i])
        M[i],M[k]=M[k],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for j in L:
            if j==i or not M[j][i]:continue
            M[j]=[u-M[j][i]*v for u,v in zip(M[j],M[i])]
    den=lcm(*(x.denominator for row in M for x in row[n:]))
    X=[tuple(int(x*den) for x in row[n:]) for row in M]
    assert matrix(A,X)==[tuple(den*int(i==j) for j in L) for i in L]
    return X,den

def codelist():
    poly=sum(1<<i for i in (0,1,5,6,7,9,11))
    v={0}
    for i in range(12):v.update({w^((poly<<i)+(1<<23)) for w in v})
    assert len(v)==4096 and Counter(t.bit_count() for t in v)=={0:1,8:759,12:2576,16:759,24:1}
    return v
CODE=codelist()
def ispoint(z):
    # For the odd branch sum(z)=24+2wt(c)+4 sum(u) = 4 mod 8.
    assert len(z)==24 and all(type(u)==int for u in z)
    b=z[0]%2
    if any((u-b)%2 for u in z) or (sum(z)-4*b)%8:return False
    w=sum((((u-b)//2)%2)<<i for i,u in enumerate(z))
    return w in CODE

def arith(n):
    # Numeric constants only. Test k>=2 uniformly at k=2.
    r=24//(n-1)
    f=[Q(n*n-1,12*n)-Q(i*(n-i),2*n) for i in range(n)]
    assert sum(f)==0 and all(2*f[i]-f[i-1]-f[(i+1)%n]==(i==0)-Q(1,n) for i in range(n))
    t=6*dot(f,f)-f[0]
    b=sum(map(abs,f))
    assert t=={7:Q(20,7),9:Q(164,27),25:Q(16276,125)}[n]
    assert b=={7:Q(12,7),9:Q(8,3),25:Q(504,25)}[n]
    for j,a in enumerate((Q(1,r),Q(1))):
        q=2+Q(2,n)
        assert q==r*f[0]
        g=q*q+r*t+6*a/n+2*q*(1-Q(2,n))-Q(2*(n-1),n*n)-(q-2)**2/24
        assert g==N2[n][j] and g*T2[n][j]==Q(4,n*n)
    def sqrt_up(a):
        y=Q(isqrt((a*10**6)//1)+1,1000)
        assert y*y>a
        return y
    q=2+Q(4,n)
    h=(q+sqrt_up((6*b-1)*q)+sqrt_up(Q(6,n)))/2
    l={7:Q('4.20'),9:Q('4.67'),25:Q('9.38')}[n]
    assert h<l and (Q(10001,10000)*l)**2<N2[n][0]
    print('n',n,'k>=2 uniform upper',h,'versus smallest first-shell square',N2[n][0])

def radii(n,V,cent):
    r=24//(n-1)
    assert len(V)==r and all(len(row)==n for row in V)
    assert all(ispoint(z) for row in V for z in row)
    C=tuple(sum(u) for u in zip(*V[0]))
    assert C==tuple(4*x for x in cent) and ispoint(C)
    assert all(tuple(sum(v) for v in zip(*row))==C for row in V)
    # y,x scaled by n sqrt(8) throughout.
    J=range(n*r)
    y=[tuple(n*a-b for a,b in zip(z,C)) for row in V for z in row]
    D=8*n*n
    for i,j in product(J,repeat=2):
        assert dot(y[i],y[j])==D*(2*(i==j)-(i//n==j//n and (i-j)%n in (1,n-1)))
    # Columns of F are the nearest vectors with their circle indicator appended.
    FT=[v+tuple(int(i//n==j) for j in range(r)) for i,v in enumerate(y)]
    Z,det=invert(FT)
    W=list(zip(*Z))
    # Solve the prescribed inner products for all n^r possibilities.
    points=[]
    for idx in product(range(n),repeat=r):
        b=tuple(8*n*(1-n*(idx[i//n]==i%n)) for i in J)
        ans=vector(Z,b)
        assert all(t%det==0 for t in ans) and not any(ans[24:])
        x=tuple(u//det for u in ans[:24])
        assert dot(x,x)==16*n*(n+1)
        s=tuple(u+v for u,v in zip(x,C))
        if any(u%n for u in s) or not ispoint(tuple(u//n for u in s)):continue
        assert vector(y,x)==b
        points.append((idx,x))
    assert len(points)==len({x for _,x in points})=={7:49,9:27,25:5}[n]
    print('First outsiders reconstructed from linear systems',n,len(points))

    def tensor(x,f):
        # F beta = (x, f) with circle sums f_j. Eliminate the center by
        # taking this affine combination of the nearest squared distances.
        rhs=x+tuple(f)
        beta=tuple(t/det for t in vector(W,rhs))
        assert vector(list(zip(*FT)),beta)==rhs
        bden=lcm(3,*(t.denominator for t in beta))
        ref=[int(t*bden) for t in beta]
        den=bden*D
        B=[[q*z for z in v] for v,q in zip(y,ref)]
        A=matrix(list(zip(*B)),y)
        R=[tuple(bden*x[i]*x[j]-A[i][j]-den*int(i==j)//(12*n) for j in I) for i in I]
        assert den%(12*n)==0 and sum(R[i][i] for i in I)==0
        assert R==list(zip(*R))
        return R,den

    size=0
    cases=[]
    for step,(idx,x) in enumerate(points):
        weights=[(Q(1,r),)*r]
        if r>1:weights.extend(tuple(Q(j==k) for j in range(r)) for k in range(r))
        for j,f in enumerate(weights):
            A,den=tensor(x,f)
            assert sum(dot(a,a) for a in A)==den**2*N2[n][int(j>0)]
            if not step and j in (0,1):cases.append((j,x,A,den))
            size+=1
    print('Original-coordinate tensor checks',size)
    for j,x,A,den in cases:
        for t in [Q(9999,10000),Q(1),Q(10001,10000)]:
            scale=t*Q(2,n)/(den*N2[n][j])
            # Q is represented by its integer numerator B and denominator s.
            a,s=scale.numerator,scale.denominator
            B=[tuple(s*int(i==k)-a*A[i][k] for k in I) for i in I]
            assert sum(B[i][i] for i in I)==24*s
            assert Q(a*a*sum(dot(u,u) for u in A),s*s)==t*t*T2[n][j]<Q(1,200)
            out=vector(Z,[dot(u,vector(B,u)) for u in y])
            grad=out[:24]
            def radius(v):return det*dot(v,vector(B,v))-dot(grad,v)
            nearest=[radius(v) for v in y]
            assert nearest==[out[24+i//n] for i in J]
            assert (min(nearest)==max(nearest))==(j==0)
            if j:assert nearest[0]==max(nearest)
            # Independently recover the original-coordinate center from B.
            U,g=invert(B)
            shift=vector(U,grad)
            assert vector(B,shift)==tuple(g*u for u in grad)
            def moved(v):
                w=tuple(2*g*det*u-z for u,z in zip(v,shift))
                return Q(dot(w,vector(B,w)),4*(g*det)**2*s*D)
            gap=Q(2,n)*(1-t)
            d0=moved(x)-moved(y[0])
            assert d0==gap
            gaps=[Q(radius(v)-max(nearest),det*s*D) for _,v in points]
            assert min(gaps)==gap and gaps.count(gap)==1
            assert all(g>0 for g in gaps[1:])
            print('Threshold, n, focus, t, target gap',n,'one' if j else 'all',t,gap)
            if j==0 and t==1:
                # Move the equalizing center by a freely chosen error
                # parallel to x, holding Q fixed. Its linear cost saturates
                # the Cauchy bound for the *average* of the nearest distances.
                assert sum(dot(x,v) for v in y)==0
                assert dot(x,x)==D*(2+Q(2,n))
    return size

def main():
    data=json.loads((HERE/'hole_witness.json').read_text(encoding='utf-8'))
    doc=(HERE.parent/'appendix-d.tex').read_text(encoding='utf-8-sig')
    centers={int(n):tuple(map(int,re.findall(r'-?\d+',v))) for n,v in
             re.findall(r'X_\{?(7|9|25)\}?=\{\}&\(([^()]*)\)',doc)}
    total=0
    for n in (7,9,25):
        arith(n)
        total+=radii(n,data[str(n)],centers[n])
    assert total==358
    print('All',total,'distance functionals and 15 threshold tests passed.')

if __name__=='__main__':main()
