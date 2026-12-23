"""Cycle vertex classification and independent deformation checks.
Reads only the integer quartics and proposed slopes, via a literal.
"""
from fractions import Fraction as Q
from math import comb, prod, floor
from itertools import combinations
from functools import cache
from pathlib import Path
import ast
if not __debug__:
    raise RuntimeError("Enable assertions")

def constants():
    src=Path(__file__).resolve().with_name('verify_rigidity.py').read_text(encoding='utf-8')
    a,=[s for s in ast.parse(src).body if isinstance(s,ast.Assign) and
        len(s.targets)==1 and ast.unparse(s.targets[0])=='CERTS']
    return ast.literal_eval(a.value)

@cache
def blocks(d):
    # p_0=p_d=0, p_1=p_{d-1}=1. Interior positive forces are
    # supported at one or two indices, of mass d+1 and barycenter d/2.
    answers=[]
    t=Q(d,2)
    sets=[]
    if d%2==0:sets.append({d//2:Q(d+1)})
    for j,k in combinations(range(1,d),2):
        if j<t<k:
            sets.append({j:(d+1)*(k-t)/(k-j),k:(d+1)*(t-j)/(k-j)})
    for f in sets:
        a=[Q(i*(i+1),2)-sum((i-j)*v for j,v in f.items() if j<i) for i in range(d+1)]
        assert a[0]==a[d]==0 and a[1]==a[d-1]==1
        if min(a[1:d])>0:
            assert all(1+2*a[i]-a[i-1]-a[i+1]==f.get(i,0) for i in range(1,d))
            answers.append(tuple(a[1:d]))
    return answers

def cycles(n):
    # Put two adjacent zeros at the start and recurse on the remainder.
    assert n%2==1
    V=set()
    def place(x):
        if len(x)==n:
            assert all(1+2*y>=x[i-1]+x[(i+1)%n] for i,y in enumerate(x))
            for i in range(n):
                V.add(x[i:]+x[:i])
            return
        place(x+(Q(0),))
        if x[-2:]==(0,0):
            for d in range(2,n-len(x)+2):
                for block in blocks(d):
                    place(x+block)
    place((Q(0),Q(0)))
    reps={min((p[i:]+p[:i]) for p in (x,x[::-1]) for i in range(n)) for x in V}
    assert (len(V),len(reps))=={7:(92,12),9:(355,31)}[n]
    assert max(sum(p)/n for p in V)<=Q(n*n-1,24)
    print('Cycle, vertices, orbits, max mean',n,len(V),len(reps),max(sum(p)/n for p in V))
    return sorted(reps)

@cache
def min4(C,t,where):
    # P(x)+t(4x+2). If a minimum is interior, the cubic derivative vanishes.
    # Exclude an open interval by the signs of the four coefficients after
    # the interval is mapped from the nonnegative line. Near a stationary
    # point use its vanishing derivative with an upper bound on |P''|.
    a,b,c,d,e=C
    a+=2*t
    b+=4*t
    assert e>0
    def val(x):return a+x*(b+x*(c+x*(d+e*x)))
    def der(x):return b+x*(2*c+x*(3*d+4*e*x))
    def sec(x):return 2*c+6*d*x+12*e*x*x
    l=Q(-1,2) if where==1 else Q(-33,20)
    h=Q(-1,2) if where==-1 else Q(1)
    if where!=-1:
        while min(der(h),sec(h),d+4*e*h)<0:h*=2
    def check(l,h,dep):
        assert dep<65
        g=der(l),3*der(l)+(h-l)*sec(l),3*der(h)-(h-l)*sec(h),der(h)
        y=min(val(l),val(h))
        if min(g)>=0 or max(g)<=0:return y
        v=max(abs(l),abs(h))
        error=(h-l)**2*(2*abs(c)+6*abs(d)*v+12*e*v*v)/8
        if error<Q(1,10**7):return min(y,val((l+h)/2)-error)
        x=(l+h)/2
        return min(check(l,x,dep+1),check(x,h,dep+1))
    return check(l,h,0)

def kernel(n):
    if n==7:return tuple(Q(x,4) for x in (2,1,0,0,0,0,1))
    assert n==9
    return tuple(Q(x,13) for x in (5,3,1,0,0,0,0,1,3))

def support(n,V,cert):
    q,c,slopes=cert
    L=Q(q)
    assert len(slopes)==len(V)+1 and len(c)==11 and L>0
    Z=tuple(Q(x,10**5) for x in c)
    U,W,T=Z[:5],(0,0)+Z[5:8],(0,0)+Z[8:]
    K=kernel(n)
    costs=[]
    for j,row in enumerate(slopes):
        assert len(row)==n+1
        t,*y=[Q(x,10**5) for x in row]
        bad=j==len(V)
        p=[0]*n if bad else V[j]
        x=[p[i]-t-sum(K[(i-j)%n]*y[j] for j in range(n)) for i in range(n)]
        z=min4(U,t,-1 if bad else 1)-L*bad
        z+=sum(min4(W,v,0)+min4(T,w,0) for v,w in zip(x,y))/n
        costs.append(z)
        if bad:
            limit=10 if n==7 else (15 if L==10 else 24)
            assert t-sum(i*abs(U[i])/2**(i+1) for i in range(1,5))>-limit
    assert min(costs)>Q('.00148')
    print('Discrete support',n,L,'extra in millionths',int(min(costs)*10**6))
    return L,(U,W,T)

@cache
def haar(a):
    n=len(a)
    assert sum(a)==1
    # Traces by sparse cycle walk. Compute the noncentered powers first.
    R=[24]
    W=[[int(i==j) for i in range(n)] for j in range(n)]
    for k in range(1,5):
        W=[[a[i]*(2*x-W[i-1][j]-W[(i+1)%n][j]) for j,x in enumerate(y)] for i,y in enumerate(W)]
        R.append(sum(W[i][i] for i in range(n)))
    p=[sum(comb(k,j)*R[j]*Q(-1,12)**(k-j) for j in range(k+1)) for k in range(5)]
    assert p[:2]==[24,0]
    _,_,x,y,z=p
    if n==25:assert (x,y,z)==(Q(11,150),-Q(1,4500),Q(307,900000))
    # Determine Haar moments by testing on two traceless symmetric matrices:
    # uu'-I/24 and uv'+vu' for orthonormal u,v.
    s=Q(23,24)
    a2=2*x/(24*26)/s
    a3=(8*y/(24*26*28))/(s**3-23*Q(1,24)**3)
    m=Q(12,24*26*28*30)*(x*x+4*z)
    h=Q(48,23*25)*((x*x+2*z)/(24*26)-2*(2*x*x+8*z)/(24*26*28)+m)
    t=s**4+23*Q(1,24)**4
    # a22*s^2 + a4*t=m, 4*a22+2*a4=h
    a4=(m-h*s*s/4)/(t-s*s/2)
    a22=h/4-a4/2
    assert (a22*s*s+a4*t,4*a22+2*a4)==(m,h)
    return a2,a3,a22,a4

def coeffs(n,polys):
    a,b,c,d,e=Q(0),Q(0),Q(0),Q(0),Q(0)
    r=24//(n-1)
    for z,f in zip(((Q(1,n),)*n,(1,)+(0,)*(n-1),kernel(n)),polys):
        t,u,v,w=haar(z)
        a+=r*f[0]
        b+=r*f[2]*312*t/16
        c+=r*f[4]*312**2*v/256
        d+=r*f[3]*312*7*u/64
        e+=r*f[4]*312*w/256
    assert min(a,b,c,e,-d)>0
    return a,b,c,d,e

def solve(A,b):
    # Rational forward and back substitution with row interchanges
    R=[list(map(Q,a))+[Q(t)] for a,t in zip(A,b)]
    n=len(b)
    assert all(len(r)==n+1 for r in R)
    for k in range(n):
        j=max(range(k,n),key=lambda i:abs(R[i][k]))
        R[k],R[j]=R[j],R[k]
        for i in range(k+1,n):
            t=R[i][k]/R[k][k]
            R[i]=[x-t*y for x,y in zip(R[i],R[k])]
    x=[Q(0)]*n
    for i in reversed(range(n)):
        x[i]=(R[i][-1]-sum(z*y for z,y in zip(x,R[i])))/R[i][i]
    assert [sum(t*z for t,z in zip(a,x)) for a in A]==list(b)
    return x

def moment(k,i):
    return prod((Q(k+2*r,24+2*r) for r in range(i)),start=Q(1))

@cache
def mixed(i,j):
    return sum(comb(j,t)*(-1)**t*moment(1,i+t) for t in range(j+1))

S=Q('34.6')
K0=Q('34.4')
negative=[-Q(i,10) for i in [1]+[15]*12+[33]*5]

def direction():
    for q,j,a,v in [(4,0,[0,1,2,4],93150),(6,1,range(4),48600),(10,3,range(6),4050)]:
        x=solve([[Q(t)**(2*i) for t in a] for i in range(len(a))],
                [196560*(4*q)**i*moment(1,i) for i in range(len(a))])
        assert min(x)>=0 and x[list(a).index(j)]==(2 if j else 1)*v
    # Supporting arc bounds with and without the relaxed covering radius
    r=Q('1.51')
    o=Q('1.95')
    assert r*r*Q('.885')>2+Q(1,2000) and r<o and (o+r)**2<12
    for i,b in enumerate(map(Q,['1.4','1.9','2.4','2.9'])):
        assert (o*o+4+2*i-r*r)>2*o*b
    for b in [Q('1.4'),Q('1.5')]:
        assert Q(20,27)*(1-b*b/4)>(2-b)**2
    for b in [Q('1.9'),Q(2)]:
        assert Q(23,50)*(1-b*b/6)>(2-Q(5,6)*b)**2
    assert 25*6>36*4 and 7*Q('2.9')>20
    # Exhibit a negative value of the quadratic form by taking p=z^2+vz+w
    # or the negative determinant of its top 2x2 part.
    Y=[K0,S-K0]+[0]*4+negative
    assert len(Y)==24 and sum(Y)==0
    for k in range(1,24):
        b=sum(Y[:k])
        if k>1:assert b==min(S,45-Q(3,2)*k,Q('3.3')*(24-k))
        for w in set([b,K0 if k==1 else (Q('3.3') if k==23 else S)]):
            t=[moment(k,i)+w*(24*moment(k,i+1)-k*moment(k,i))/(k*(24-k)) for i in range(5)]
            m=t[0]*t[2]-t[1]**2
            if m<=0:
                assert m<0 and w!=b
                continue
            a,c=solve([[t[0],t[1]],[t[1],t[2]]],[-t[2],-t[3]])
            proj=t[4]+a*t[2]+c*t[3]
            assert proj<0
    assert [sum((-x)**i for x in Y[6:]) for i in (2,3,4)]==list(map(Q,['81.46','220.186','653.7106']))
    assert 24+sum(x*x for x in Y)<36*36
    print('Sections, projection polynomials and partial sums passed')

def frame():
    # Restrict the averaged sign inequality to one special axis.
    # Form the residual directly, before s is eliminated.
    for c,d,u,v in [('.192','.0415','.216','0'),('.164','.02','.092',Q(7,30)),('.195','.0452','.247','-.045')]:
        c,d,u,v=map(Q,(c,d,u,v))
        def f(s,T,w):
            return 2*c*(w+s)-c*c*(1+w)+2*d*(T+23*s-w)-d*d*(22+T+s-w)-4*s
        assert f(1,0,0)<f(0,0,0)
        def res(T,w):return f((T-w)/21,T,w)
        assert res(Q(0),Q(1))-res(Q(0),Q(0))>Q(1,3)
        for T in [Q(0),Q(24,23),Q(6,5)]:assert res(T,u+v*T)>0
    c=Q(1,4000)
    t=Q(6,5)
    assert (Q(1,4)-t/8-Q(5,2)*c)**2>(1+c)*Q('.0095')
    assert Q('.3')-t/4-Q('7.2')*c+Q('.0095')/5==Q('.0001')
    assert t/22+c<Q('.235')**2 and 1+c<Q('1.001')**2
    assert 2*Q('.885')>Q('1.236')**2 and Q('1.5')*Q('.885')>1+c
    assert 24*(1-Q('.005'))-1==Q('22.88')>Q('22.75')
    print('Exact and relaxed frame signs passed')

def endpoints(data):
    # Direct comparison of the two determinants
    Y=[23,S-23]+[0]*4+negative
    for j,f in [(32,'1.616'),(56,'1.389')]:
        det=prod(1+Q(1+x,j) for x in Y)
        assert det>Q(f)>Q(400,289)
    def M(K):return K*K+(S-K)**2
    for L,l,r,pt,cap in [(10,Q(23),Q('29.8'),(56,94),('7.086','9.841')),
                          (18,Q('29.8'),K0,(94,119),('13.622','16.642'))]:
        a,b,c,d,e=data[9,L]
        def T(K):
            H=d/7+e*K
            assert H<0
            return H/S+c/312
        B=b+164*c/312
        D=B+2*T(l)*M(r)
        assert T(l)<T(r)<0 and D>2 and 4*D+2*T(l)*(4*r-2*S)**2>1
        for K,J,u in zip([l,r],pt,map(Q,cap)):
            V=(M(K)+82)/312
            # Express the upper polynomial by positive and negative traces.
            t3=M(K)**2/S
            mean=a+V*(b+c*V)+(d*(t3-221)/7+e*(K*t3+654))/312
            assert mean<u<min(L,Q(2*(J-23),9))
            assert Q('.184')*J+Q('12.5')<=K
            j=(J-1 if J>56 else J)
            assert Q('.184')*j+Q('12.62')<=K
            assert u<min(L-(Q('.15') if L==10 else Q('.24')),Q(2*(j-23),9)-Q('.11'))
            print('Short route',L,J,K,'expectation (millionths, rounded up)',-((-mean*10**6)//1))
    assert Q('16.642')<min(18-Q(24,20),Q(2*(101-23),9)-Q(11,20))

def simplex():
    n=25
    # Solve (G+11'/25)g=e_0-1/25 and test the closed expression separately.
    A=[[2*int(i==j)-int((i-j)%n in {1,n-1})+Q(1,n) for j in range(n)] for i in range(n)]
    G=solve(A,[int(i==0)-Q(1,n) for i in range(n)])
    assert G==[Q(52,25)-Q(i*(n-i),50) for i in range(n)]
    v=sum(x*y*(A[i][j]-Q(1,n))**2 for i,x in enumerate(G) for j,y in enumerate(G))
    assert v==Q(16276,125)<Q('11.42')**2
    assert Q('2.08')+Q('11.42')+Q('.271')<Q(2*175,25)
    t,z,a4,b4=haar((Q(1,n),)*n)
    assert b4<0
    assert (t,z,a4+b4)==(Q(11,44850),-Q(1,8633625),Q(901,5396015625))
    a,b=Q('.0161'),Q('.271')
    assert Q(11,150)<b*b
    val=a**3*b+(a*a-a*b)*t-(a+b)*z-(a4+b4)
    assert val<-Q(9,10**9)
    assert (Q(1,14)-Q(1,18))**2<a*a*(1-Q(24,36**2))
    assert Q(4,24)>Q(1,14)**2
    c=Q(333,10000)
    assert Q(24,23)*(Q(92,625)-Q(1,12))>2*c
    h=Q('3.3')
    assert 10*h<=S<11*h
    bound=24+10*h*h+(S-10*h)**2
    vK=2+c*(K0-h)
    assert bound==Q('135.46') and 144*vK*vK-(bound+S*K0)>1 and 288*c*vK<S
    print('25-cycle displacement and moment bounds passed')

def tilt(lo,hi):
    if lo==0:return Q(1),Q(-1)
    # d=-x. Expand m, u3 in x=1+h, V and compute the affine
    # factors directly from the projected moments.
    l=lo+1
    r=hi+1
    q=[1,round(8*lo-58)]
    t=Q(2,23*25)
    v=Q(8,23*25*27)
    def linear(i,j):
        z=mixed(i,j)
        return z,(z-24*mixed(i+1,j))/23
    def dot(f,g,k,h=0):
        return sum(u*y*linear(i+j,k)[h] for i,u in enumerate(f) for j,y in enumerate(g))
    W=[a+b*l for a,b in (linear(i,0) for i in range(5))]
    p=solve([W[i:i+3] for i in range(3)],[-t*(mixed(i,2)+q[1]*mixed(i+1,2)) for i in range(3)])
    a0,a1=dot(p,p,0)+2*t*dot(p,q,2),dot(p,p,0,1)
    b0,b1=t*dot(q,q,2),t*dot(q,q,2,1)
    c=v*dot(q,q,3)
    assert c>0
    z=Q(24,23)
    # Polynomials BEFORE multiplying by -1/(7*312*c).
    m2=[312**2*a0,312**2*a1]
    m1=[312*b0,312*(b1-3*c/23),-624*z*a0,-624*z*a1]
    m0=[0,0,-z*b0,-z*b1+c*z*Q(25,23),z*z*a0,z*z*a1]
    # Symmetric multi-affine form: choose the r endpoint j times.
    def coeff(P,j):
        x=[r]*j+[l]*(5-j)
        return -sum(y*sum(prod(a) for a in combinations(x,i))/Q(comb(5,i)) for i,y in enumerate(P))/(7*312*c)
    def lower(P):return min(coeff(P,j) for j in range(6))
    assert lower(m0)>=0
    f,g=[Q(floor(10000*lower(P)),10000) for P in (m2,m1)]
    assert f>0
    return f,g

def regions(data):
    # Enforce an upper limit by strict positivity on [0,U], without
    # finding a maximizer or rounding its value. Put V=Ut/(1+t).
    # A quadratic with positive endpoint coefficients is positive on
    # t>=0 iff the middle coefficient is >=0 or its discriminant is <0.
    grid=[Q(0)]+[Q(i,20) for i in range(20,43)]+[Q('2.3')]
    slopes=[(u,*tilt(t,u)) for t,u in zip(grid,grid[1:])]
    for eps,start,threshold in [(Q(0),92,Q('.963601')),(Q('.01'),91,Q('.995292'))]:
        cases=0
        used={k:0 for k in data}
        @cache
        def works(r,f,g,K,n,L):
            A=1+r
            U=min(S*(K+A)/312,(K/7-g)/f)
            assert U>0
            a,b,c,d,e=data[n,L]
            z=d+7*e*(K-A)
            if z>=0:return None
            def test(limit):
                x=limit*threshold-a
                if x<=0:return False
                for m,y in [(f,g),(Q(312)/(7*S),-2*A/7),(1,-1)]:
                    p=U*(b+e*K*A+z*y)
                    q=U*U*(c+z*m)
                    r0=x-p-q
                    r1=2*x-p
                    if r0>0 and (r1>=0 or r1*r1<4*x*r0):return True
                return False
            return test
        for r,f,g in slopes:
            for b in range(start,541):
                J=Q(b,4)
                j=J+Q(1,4)
                K=min(K0,r-1+12*eps+min(Q(54,125)*j,Q(23,125)*j+Q(56,5),Q(247,500)*j-Q(54,25)))
                if b==540:assert K==K0
                # Last bin extends to infinity. Its K and worst denominator are fixed.
                for n,L in data:
                    cost=10 if n==7 else 15 if L==10 else 24
                    bound=min(L-cost*eps,2*(J-(n+1)*r)/n-11*eps)
                    if bound<=0:continue
                    test=works(r,f,g,K,n,L)
                    if test and test(bound):
                        used[n,L]+=1
                        cases+=1
                        break
                else:raise AssertionError((r,J,K))
        assert cases==24*(541-start)==sum(used.values())
        print('Rectangles, threshold, counts in certificate order',cases,threshold,list(used.values()))
        works.cache_clear()

def run():
    direction()
    frame()
    data={}
    D=constants()
    assert set(D)=={7,9}
    for n in (7,9):
        V=cycles(n)
        for row in D[n]:
            L,P=support(n,V,row)
            assert (n,L) not in data
            data[n,L]=coeffs(n,P)
    assert list(data)==[(7,Q(x)) for x in ('3','3.8','4.9','6.1')]+[(9,Q(x)) for x in ('5','6.75','10','18')]
    endpoints(data)
    simplex()
    regions(data)
    print('Deformation bounds independently checked')

if __name__=='__main__':run()
