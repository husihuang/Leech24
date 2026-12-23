"""Stress tests for replacing the all-exterior bound by shell truncation.
Enumerate actual sites directly in the Golay cosets. Verify both families
of counterexamples in Appendix F. No imports from other checkers.
"""
from fractions import Fraction as F
from itertools import product, accumulate
from math import isqrt
from pathlib import Path
from collections import defaultdict
import json
import re

if not __debug__:raise SystemExit("Assertions required")
HERE=Path(__file__).resolve().parent
I=range(24)
T2={7:F(24,6035),9:F(24,13163),25:F(24,519467)}

def dot(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))

def q(x):
    return dot(x,x)

def mix(w,V):
    assert len(w)==len(V)
    return tuple(dot(w,c) for c in zip(*V))

def all_sites(n,C,depth):
    """Vectors in units 1/(n sqrt(8)), no Gram or inverse-Laplacian filter."""
    top=16*n*(n+depth)
    R=isqrt(top)
    shifts={}
    for j in I:
        for digit in range(4):
            v=n*digit-C[j]
            rows=[((v+4*n*k)**2,k%2,v+4*n*k)
                  for k in range(-((R+v)//(4*n)),(R-v)//(4*n)+1)]
            assert rows and all(a<=top for a,b,t in rows)
            shifts[j,digit]=sorted(rows)
    points=defaultdict(set)
    gen=sum(1<<i for i in (0,1,5,6,7,9,11))
    def extend(index,length,t):
        if length+minimum[index]>top:return
        if index==24:
            if t:return
            k,s=divmod(length-16*n*n,16*n)
            assert s==0 and 0<=k<=depth
            w=tuple(x)
            assert w not in points[k] and q(w)==length
            points[k].add(w)
            return
        for a,b,u in options[index]:
            if length+a+minimum[index+1]>top:break
            x.append(u)
            extend(index+1,length+a,t^b)
            x.pop()
    for mask in range(4096):
        code=0
        for j in range(12):
            if mask>>j&1:code^=gen<<j
        code|=(code.bit_count()%2)<<23
        for parity in [0,1]:
            options=[shifts[i,parity+2*((code>>i)&1)] for i in I]
            minimum=[0]*25
            for i in reversed(I):minimum[i]=minimum[i+1]+options[i][0][0]
            x=[]
            extend(0,0,parity)
    return [sorted(points[k]) for k in range(depth+1)]

def as_rings(n,C,table,near):
    Y=[[tuple(n*a-b for a,b in zip(z,C)) for z in row] for row in table]
    assert len(Y)*(n-1)==24 and all(len(row)==n for row in Y)
    assert sorted(y for row in Y for y in row)==near
    for j,row in enumerate(Y):
        for k,col in enumerate(Y):
            for i,u in enumerate(row):
                for h,v in enumerate(col):
                    a=(2*(h==i)-((h-i)%n in (1,n-1)))*(j==k)
                    assert dot(u,v)==a*8*n*n
    return Y

def labels(n,Y,x,k):
    # Solve n*x = sum(beta_i*y_i) by two cyclic differences.
    D=8*n*n
    defects=[]
    beta=[]
    for row in Y:
        E=[]
        m=[]
        for y in row:
            t,r=divmod(dot(y,x),8*n)
            assert not r and (k-t)%n==0
            m.append((k-t)//n)
            E.append(t)
        assert min(m)>=0 and sum(m)==k
        prefix=[0]+list(accumulate(E[:-1]))
        assert sum(prefix)%n==0
        slope=[sum(prefix)//n-t for t in prefix]
        b=list(accumulate(slope))
        b=[t-min(b) for t in b]
        assert all(2*b[i]-b[i-1]-b[(i+1)%n]==E[i] for i in range(n))
        beta.extend(b)
        defects.append(m)
    assert mix(beta,[y for row in Y for y in row])==tuple(n*u for u in x)
    return defects,beta

def single(n,Y,x,k,early):
    D=8*n*n
    s=F(k,2*n+k)
    assert 0<s<=F(1,8)
    d=2*s*s
    t=s*(1-s)*(1-3*s*s)
    u=1+d
    v=d*(1-s)**2
    qx=F(q(x),D)
    a=u-v*qx
    assert qx==2*(1+s)/(1-s) and a==1-2*s*s+4*s**4
    assert 4*v<t and 4*(a-2*t)>2+4*s**4
    H=23*(u-1)+a-1
    mu=H/24
    assert 0<H<=F(705,1024)<F(735,1000)
    rel2=F(23,24)*((u-a)/(1+mu))**2
    if k==2:
        assert rel2<(4*s*s)**2<T2[n]
        if n==25:assert a*u**23<F(400,289)
    # Substitute the actual coordinates into all linearized near tests,
    # plus the earlier layers. a is the eigenvalue of Q in direction x.
    def linear(y):
        p=F(dot(x,y),D)
        return F(q(y),D)*u-v*p*p-2*t*p
    def direct(y):
        # Shift in original coordinates by t*x/a.
        w=tuple(F(p)-t*z/a for p,z in zip(y,x))
        return u*F(q(w),D)-v*F(dot(w,x),D)**2
    vals=[linear(y) for y in early]
    assert min(vals)==2+4*s**4
    gap=2-direct(x)
    assert gap==2-qx*(a-t)**2/a>0
    pol=1-5*s-s*s+7*s**3+s**4-13*s**5-7*s**6-s**7
    assert (1-s)*a-(1+s)*(a-t)**2==s*s*pol and pol>F(35,100)
    m,beta=labels(n,Y,x,k)
    # H is zero on an actual shortest difference x-y and on no
    # shorter lattice vector. The general argument uses evenness.
    y=next(y for row in Y for y in row if dot(x,y)*n==k*D)
    w=tuple(p-r for p,r in zip(x,y))
    assert q(w)==4*D and v*F(dot(x,w),D)**2==4*d
    W=2*t*sum(beta)/(n*n*mu)
    L=2*(1-(n+1)*(1-a))/(n*mu)
    assert W>L
    return gap,m

def with_density(n,Y,x,m,points):
    # For n=7,9 choose four consecutive zero entries in some ring.
    D=8*n*n
    B={7:F(1,20),9:F(3,50)}[n]
    e=F(1,1000)
    j,i=next((j,i) for j,row in enumerate(m) for i in range(n)
             if all(not row[(i+r)%n] for r in range(4)))
    A=[Y[j][(i+r)%n] for r in range(4)]
    v=mix((5,9,9,5),A)
    w=mix((1,-3,3,-1),A)
    h=Y[(j+1)%len(Y)]
    g=Y[(j+2)%len(Y)]
    r=mix((1,-1,1,-1),[h[0],h[2],g[0],g[2]])  # r=2a
    assert [q(z) for z in (v,w,r)]==[82*D,70*D,8*D]
    assert all(dot(a,b)==0 for a,b in ((v,w),(v,r),(w,r)))
    assert dot(x,w)==0 and dot(x,v)*n==56*D
    T=F(28,5)*B+22*e
    det=(1-e)*(1+e)**22*(1+e+F(28,5)*B)
    assert 0<T<F(735,1000) and det<F(400,289)
    def form(y):
        return (1+e)*F(q(y),D)-e*F(dot(y,r),2*D)**2+F(2,25)*B*F(dot(w,y),D)**2
    def linear(y):return form(y)-2*B*F(dot(v,y),D)
    def moved(y):
        z=tuple(F(a)-B*b/(1+e) for a,b in zip(y,v))
        return form(z)
    short=mix((1,-1),[h[0],h[2]])
    assert q(short)==4*D and form(short)==4
    assert min(map(linear,points[0]))>=2+e
    lo=(1-e)*(2+F(2,n))-56*B/n+82*B*B/(1+e)
    hi=(1+e)*(2+F(4,n))-112*B/n+82*B*B/(1+e)
    assert min(map(linear,points[1]))+82*B*B/(1+e)>=lo>2
    assert moved(x)==linear(x)+82*B*B/(1+e)<=hi<2
    assert lo-2=={7:F(1577,17875),9:F(21257,150150)}[n]
    assert hi-2=={7:F(-10613,500500),9:F(-21949,4504500)}[n]

def main():
    doc=(HERE.parent/'appendix-d.tex').read_text(encoding='utf-8-sig')
    centers={int(n):tuple(4*int(a) for a in re.findall(r'-?\d+',p)) for n,p in
             re.findall(r'X_\{?(7|9|25)\}?=\{\}&\(([^()]*)\)',doc)}
    table=json.loads((HERE/'hole_witness.json').read_text(encoding='utf-8'))
    totals=[]
    tested=prior=0
    for n in (7,9,25):
        depth=7 if n==25 else 2
        C=centers[n]
        points=all_sites(n,C,depth)
        print('Direct site counts',n,list(map(len,points)),flush=True)
        assert list(map(len,points))=={7:[28,49,196],9:[27,27,81],
                                        25:[25,5,5,10,15,25,35,55]}[n]
        Y=as_rings(n,C,table[str(n)],points[0])
        totals.append(len(points[2]))
        for k in range(2,depth+1):
            early=[w for layer in points[:k] for w in layer]
            gaps=set()
            for x in points[k]:
                gap,m=single(n,Y,x,k,early)
                gaps.add(gap)
                tested+=1
                prior+=len(early)
                if n<=9:with_density(n,Y,x,m,points)
            assert len(gaps)==1
            print('Targeted points, (n,k), exact gap, prior sites checked per target',
                  len(points[k]),(n,k),next(iter(gaps)),len(early))
            if k==7:
                x=points[k][0]
                assert all((a+b)%n==0 for a,b in zip(x,C))
                val=tuple((a+b)//n for a,b in zip(x,C))
                assert val==(-2,0,2,2,2,0,0,0,-2,-2,-2,-2,0,0,0,2,2,2,2,2,0,-2,-2,-2)
                assert gap==F(36753473743574,2704237127880075)
                print('Layer seven witness numerator',val)
    assert (tested,prior)==(422,31716)
    print("All",tested,"targeted examples and",prior,"earlier-site inequalities passed.")
    assert totals==[196,81,5]
    print('All 282 second-shell examples, including density tests, passed.')
if __name__=='__main__':main()
