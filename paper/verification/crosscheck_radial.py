"""Second implementation of the radial inequalities in the 24D manuscript.
Only the parameter lists are read from verify_analytic.py. No assertions,
polynomial operations, error bounds or stopping criteria are imported.
The final test is a norm bound on a power series about an interval midpoint.
Run inside the directory of verify_analytic.py, with assertions enabled.
"""
from fractions import Fraction as Q
from math import comb, factorial, lcm
from functools import lru_cache
from time import perf_counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_analytic as params

A=Q(3141592653589793,10**15)
B=A+Q(1,10**15)
BITS=600
S=1<<BITS
N=80
ETA=Q(0)
DIL=Q(1)
K=Q(1000)
KNOT=Q(13,3)

def up(x,d):
    return (x+d-1)//d

@lru_cache(None)
def choose(n):
    return tuple(comb(n,j) for j in range(n+1))

def multiply(a,b):
    # All coefficients in a and b are integers, no scaling here.
    if len(a)>len(b):a,b=b,a
    if len(a)==1:return [a[0]*x for x in b]
    if len(a)*len(b)<1200:
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):c[i+j]+=x*y
        return c
    # Kronecker substitution in base 256^d. Pack absolute signs separately.
    width1=max(abs(x).bit_length() for x in a)
    width2=max(abs(x).bit_length() for x in b)
    bits=width1+width2+len(a).bit_length()+2
    d=(bits+7)//8
    def pack(v):
        p=b"".join(max(0,x).to_bytes(d,'little') for x in v)
        n=b"".join(max(0,-x).to_bytes(d,'little') for x in v)
        return int.from_bytes(p,'little')-int.from_bytes(n,'little')
    n=len(a)+len(b)-1
    half=1<<(8*d-1)
    offset=int.from_bytes(half.to_bytes(d,'little')*n,'little')
    u=pack(a)*pack(b)+offset
    data=u.to_bytes(d*n,'little')
    return [int.from_bytes(data[i:i+d],'little')-half for i in range(0,d*n,d)]

class Box:
    # (sum c[i]*x**i + [-e,e])/S, -1 <= x <= 1.
    __slots__='c','e'
    def __init__(self,c,e=0):
        assert e>=0
        self.c=c
        self.e=e
    def __add__(x,y):
        if not isinstance(y,Box):y=num(y)
        z=x.c.copy()
        z.extend([0]*(len(y.c)-len(z)))
        for i,a in enumerate(y.c):z[i]+=a
        return Box(z,x.e+y.e)
    __radd__=__add__
    def __neg__(x):
        return Box([-t for t in x.c],x.e)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return (-x)+y
    def __mul__(x,y):
        if not isinstance(y,Box):
            a,b=y.numerator,y.denominator
            return Box([(c*a)//b for c in x.c],up(abs(a)*x.e,b)+(b!=1)*len(x.c))
        eps=x.e*(y.e+sum(map(abs,y.c)))+y.e*sum(map(abs,x.c))
        z=multiply(x.c,y.c)
        return Box([t>>BITS for t in z],len(z)+up(eps,S))
    __rmul__=__mul__
    def __truediv__(x,y):return x*Q(1,y)
    def __pow__(x,n):
        if n==0:return num(1)
        if n==1:return x
        y=x**(n//2)
        return y*y*x if n%2 else y*y
    def lower(x):
        assert len(x.c)==1
        return Q(x.c[0]-x.e,S)
    def upper(x):
        assert len(x.c)==1
        return Q(x.c[0]+x.e,S)

def num(x):
    return Box([S*x.numerator//x.denominator],int(S%x.denominator!=0))

X=Box([0,S])
def segment(l,r):
    return num((l+r)*Q(1,2))+(r-l)*Q(1,2)*X

def bisect(c):
    # Exact coefficients for 2^n p((x+1)/2) and 2^n p((x-1)/2).
    n=len(c)-1
    pos=[0]*(n+1)
    neg=[0]*(n+1)
    for k,a in enumerate(c):
        w=pos if k%2==0 else neg
        a<<=n-k
        if a:
            for j,t in enumerate(choose(k)):w[j]+=a*t
    return [x+y for x,y in zip(pos,neg)],[(y-x if j%2 else x-y) for j,(x,y) in enumerate(zip(pos,neg))]

def certify(p):
    # Discard a tail only after charging its entire norm to the error.
    c,e=p.c,p.e
    bound=max(map(abs,c))>>260
    m=len(c)
    while m>1 and abs(c[m-1])<=bound:
        e+=abs(c[m-1])
        m-=1
    def visit(c,e,j):
        if c[0]>e+sum(map(abs,c[1:])):return 1
        assert c[0]>e and j>0, (m,j,c[0].bit_length(),e.bit_length(),c[0]>0)
        plus,minus=bisect(c)
        d=e<<(len(c)-1)
        return visit(plus,d,j-1)+visit(minus,d,j-1)
    return visit(c[:m],e,60)

def complex_exp(x,y):
    # exp(x+iy) as a disk in the L1 norm, using forward Taylor terms.
    # x and y are rationals. Evaluate at 1/64 of the argument first.
    h=lcm(x.denominator,y.denominator)
    a,b,d=int(x*h),int(y*h),64*h
    assert abs(a)+abs(b)<=8*d
    u,p,v=S,0,0
    re,im,err=S,0,0
    for k in range(1,211):
        u,p=(a*u-b*p)//(k*d),(b*u+a*p)//(k*d)
        v=up((abs(a)+abs(b))*v,k*d)+2
        re+=u
        im+=p
        err+=v
    assert 2*8**211*S<factorial(211)
    err+=1
    for _ in range(6):
        err=up((2*(abs(re)+abs(im))+err)*err,S)+2
        re,im=(re*re-im*im)>>BITS,(2*re*im)>>BITS
    return re,im,err

@lru_cache(maxsize=4096)
def series(l,r,a,b=0,phase=0):
    # Re exp((a+ib) x+i phase), x midpoint+(r-l)t/2.
    c=(r+l)*Q(1,2);d=(r-l)*Q(1,2)
    u,v,e=complex_exp(a*c,b*c+phase)
    if d==0:return Box([u],e)
    f,g=a*d,b*d
    h=lcm(f.denominator,g.denominator)
    i,j=int(f*h),int(g*h)
    assert abs(i)+abs(j)<=3*h
    err=e+up(2*(abs(u)+abs(v)+e)*3**(N+1),factorial(N+1))
    z=[u]
    for k in range(1,N+1):
        u,v=(i*u-j*v)//(k*h),(j*u+i*v)//(k*h)
        e=up((abs(i)+abs(j))*e,k*h)+2
        err+=e
        z.append(u)
    return Box(z,err)
def single(x):
    return series(0,0,0) if x==0 else series(1,1,Q(x))
def lag(w,swap=False):
    # Integer recurrence, m! L_m^11(t).
    n=len(w)-1
    den=factorial(n)*lcm(*(x.denominator for x in w))
    c=[0]*(n+1)
    u,v=[1],[12,-1]
    for m,z in enumerate(w):
        a=Q(den,factorial(m))*z
        assert a.denominator==1
        s=a.numerator*(-1 if swap and m%2 else 1)
        for j,x in enumerate(u):c[j]+=s*x
        nxt=multiply(v,[2*m+14,-1])
        for i,x in enumerate(u):nxt[i]-=(m+1)*(m+12)*x
        u,v=v,nxt
    assert c[-1]
    return c,den

def local(p,l,r):
    # Return exact numerator, denominator in t, for L(2*A*x).
    v,d=p
    n=len(v)-1
    c,h=A*(l+r),A*(r-l)
    k=lcm(c.denominator,h.denominator)
    C=int(c*k);D=int(h*k)
    powers=[1]
    for _ in range(n):powers.append(powers[-1]*C)
    out=[0]*(n+1)
    for j,s in enumerate(v):
        scale=s*k**(n-j)
        for i,t in enumerate(choose(j)):
            out[i]+=powers[j-i]*(scale*t)
    return [s*D**i for i,s in enumerate(out)],d*k**n

def lp(p,l,r):
    v,d=local(p,l,r)
    return Box([(x<<BITS)//d for x in v],len(v))

def ray(p,a,sign=1,offset=0):
    # Check finite intervals of increasing length, then use the tail signs.
    count=0
    for k in range(11):
        v,d=local(p,a-1,a+1)  # coefficient expansion about a
        if all(sign*x>=0 for x in v) and sign*v[0]>offset*d:return count+1
        b=a+2**k
        v,d=local(p,a,b)
        w=[x*sign for x in v];w[0]-=offset*d
        count+=certify(Box(w))
        a=b
    raise ValueError('the half-line was not proved')

@lru_cache(None)
def weight(l,r):
    # Integrals of the edge cones. Z=96 lambda w (1+.56x)^2.
    q=segment(l,r)
    m,a,b,t,p=Q('0.7435'),Q(33,2),Q('16.218'),Q('4.8561'),Q(23,2)
    theta,zeta,lam=Q('0.18'),Q('0.17'),Q('0.07')
    x=(q/4-1)/DIL
    delta=x-Q(1,24)
    w=Q(1,96)+3*x*x/4
    z=96*lam*w
    d=1+Q('0.56')*x
    Z=z*d*d
    U=m+a*delta
    ds=delta*delta
    e=Q(99,10)*ds
    assert r<=KNOT or l>=KNOT
    L=(x-Q(1,12))**2 if l>=KNOT else num(0)
    JD=zeta*a*d*(2*L+8*ds/23)-theta*t*e
    ZV=(Z*(1+p*m+(p+1)*b*delta-p*a*Q('0.9787')*ds
           +4*zeta*U*ds/23-2*zeta*(23*m-a*delta)*L)
        -t*e*z*d+JD*JD)/(p+1)
    certify(Q('1.06')*U*Z-ZV)
    fac=Q('0.650353')*DIL**12/(1+K*ETA)/(600*Q('321.1342'))
    return U**23*Z**25,fac**2*q/2*ZV**25*series(l,r,2*A)

def transfer(l,r,g,u):
    q=segment(l,r)
    h=(l+r)*Q(1,2)
    if h>8:
        t=(q-8)/g
        y=(h-8)/g
        return ((u[0]+u[1]*(2-t) if y<2 else num(0))+
                (u[2]*(5-t) if y<5 else num(0)))
    d=(8-q)/g
    y=(8-h)/g
    if y<2:return u[3]+u[4]*(2-d)
    return ((-24*u[2]*(5-d) if y<5 else num(0))-
            (4048*u[5] if y<4 else 0))

def welch(l,r,u,chosen=False):
    c=(l+r)*Q(1,2)
    if abs(c-8)>2:return num(1),num(0)
    q=segment(l,r)
    z=10*(q-8) if c>=8 else 10*(8-q)
    v=10*abs(c-8)
    m=v.numerator//v.denominator
    assert 0<=m<20
    f=(sum(u[m+1:])+u[m]*(m+1-z))
    t=q/8-1
    den=1+2*t
    return den,f*((-23 if c<8 or chosen else 1)*den-23*t*t)

def compare(y,g=0,rows=()):
    # All breaks of I, W, Wi and Vg, including both one-sided limits.
    P=lag(y[:70])
    k=y[70]
    assert k<0 and all(t<=0 for t in y[71:91])
    D=lag(y[:70],True)
    rays=ray(D,Q('2.56'))+ray(P,48 if rows else 10,-1)
    t0=perf_counter()
    pieces={Q(i,10) for i in range(40,101)}|{KNOT}
    if g:pieces|={8+j*g for j in range(-5,6)}
    if rows:pieces|={10+Q(i,2) for i in range(1,77)}
    br=sorted(pieces)
    assert len(y)==91+6*bool(g)+bool(rows)
    bands=checks=0
    cases=[(l,r,False) for l,r in zip(br,br[1:])]
    if ETA and not g:cases.append((Q(8),8+4*ETA,True))
    for l,r,chosen in cases:
        mid=(l+r)/2
        if abs(mid-8)<g:
            assert l>=8-g and r<=8+g
            continue
        v=-lp(P,l,r)
        for a,f,p,w in rows:
            assert w>0 and a>Q(1,2)
            v+=w*(a/(2*A))**12*series(l,r,A-a/2,f/2,p)
        if l<10:
            den,z=welch(l,r,y[71:91],chosen)
            extra=transfer(l,r,g,y[91:97]) if g else num(0)
            total=(k*int(mid<8 or chosen)+extra/10**8)*den+z/10**8
            v=den*v-series(l,r,A)*total
        try:
            checks+=certify(v)
            if (r<=8 or chosen) and rows:
                a,b=weight(l,r)
                checks+=certify(v*v*a-y[-1]**2*den*den*b)
            bands+=1
        except AssertionError:
            print('Check interval',l,r,'gap',g,flush=True)
            raise
    print('bands, tests, ray tests',bands,checks,rays,round(perf_counter()-t0,3),flush=True)
    return Q(P[0][0],P[1]),Q(D[0][0],D[1])

def angle_density():
    data=list(map(Q,params.ANGLE.split()))
    P,D=lag(data),lag(data,True)
    ray(P,4,-1);ray(D,0)
    b=sorted({Q(j,10) for j in range(40,81)}|{KNOT})
    count=0
    if ETA:b.append(8+4*ETA)
    for l,r in zip(b,b[1:]):
        y=lp(P,l,r)
        a,c=weight(l,r)
        count+=certify(y*y*a-c)
    q=Q(20,17) if ETA else Q(117582,100000)
    t=Q("4.8561")
    L=log_interval(Q("1.282678")/q)[1]
    u,v=Q(P[0][0],P[1]),Q(D[0][0],D[1])
    # The modified weight was divided by this factor.
    u*=1+K*ETA;v*=1+K*ETA
    assert v>0 and q*(1-t*L-1000*ETA)-u+v/q>0 and 1+t-t*L-1000*ETA-v/q**2>0
    assert Q(1,q)>=Q(".85")
    print("Weighted edge comparison passed",count)

def log_interval(t):
    z=(t-1)/(t+1)
    assert 0<=z<1
    b=2*sum(z**(2*i+1)/(2*i+1) for i in range(30))
    return b,b+2*z**61/(61*(1-z*z))

def transfer_test(c):
    assert len(c)==6 and c[2]<=0 and c[5]<=0
    # Work with total low and high excess, not average.
    for n in range(25):
        z=24-n
        for d,u in ((2,0),(1,1),(1,0)):
            for v in (0,Q(u,3),u,3*u,3):
                low=n*u;high=z*v
                total=Q(comb(n,4))
                for i in (1,2,3):
                    if i<=n and 4-i<=z:
                        t=low*comb(n-1,i-1)*comb(z,4-i)-high*comb(n,i)*comb(z-1,3-i)
                        total+=max(0,t)/Q(i)
                assert c[0]*n+c[1]*low+c[2]*(72+low-high)+c[3]+c[4]*(2-d)>=c[5]*total

def density_comparisons():
    upper=Q("1.01")
    for i,(g,d,y) in enumerate(params.DENS,2):
        assert g==Q(i,100)
        s=g/8
        T=Q(1,100000)
        from math import isqrt
        x=4*s*(23-22*s)
        T*=1+isqrt((x*10**10)//1)
        assert T*T>x
        assert 8192*upper*(1+(T-22*s+(Q("0.0001") if ETA else 0))/24)**12<10240
        transfer_test(y[91:97])
        p,h=compare(y,g)
        assert h>0
        upper=(p-y[70]*2*(2**24-1))/h
        assert upper<d
    assert upper<(Q(".85") if ETA else Q(".85045")) and g==Q(".08")
    print("Seven density comparisons passed")

def cos0(p):
    x,y,e=complex_exp(Q(0),p)
    return Q(x-e,S)

def bound_below(y,g,rows,rho):
    if g:transfer_test(y[91:97])
    P,H=compare(y,g,rows)
    t=Q('4.8561');lam=y[-1]
    assert lam>0
    lo,hi=log_interval(Q("1.282678")*rho)
    i=sum(w*(a/(2*A))**12*cos0(p) for a,f,p,w in rows)
    alpha=(2*(1-t*hi)+t)/rho
    beta=(1-t*lo+t)/rho**2
    assert i-P+y[70]*(2**25-2)+lam*alpha>0
    tail=2*sum(w*(2*a*B/A)**12*single(12-24*a).upper() for a,f,p,w in rows)
    assert 0<tail<Q(1,10**5)
    # Appendix G absorbs the error in the coefficient of rho.
    return H-lam*beta-tail-lam*(1000+K)*ETA

def e_bounds(y,moments,b,js,has_weight):
    # Recheck the scalar bounds on the intermediate lattice.
    assert sum(a for a,t in moments)==1 and all(u>0 and b*t>A for u,t in moments)
    if not has_weight:y=[*y,Q(0)]
    z,u=y[-2:]
    assert u<=0
    p,d=lag(y[:-2]),lag(y[:-2],True)
    ray(d,Q("0.64")*b)
    ray(p,Q(38),-1,1)
    arcs={Q(4,b),Q(8,b),Q(16,3*b)}|{Q(i,3) for i in range(6,115)}
    arcs=sorted(x for x in arcs if x>=Q(4,b))
    assert arcs[0]==Q(4,b) and arcs[-1]==38
    cases=[(l,r,False) for l,r in zip(arcs,arcs[1:])]
    if ETA:cases.append((Q(8,b),(8+4*ETA)/b,True))
    for l,r,chosen in cases:
        a=-lp(p,l,r)
        a-=series(l,r,A)*(z*int(b*r<=8 or chosen)+u*int(3*b*r<=16))
        for k,t in moments:
            a-=series(l,r,A-b*t)*k
        certify(a)
    P,H=Q(p[0][0],p[1]),Q(d[0][0],d[1])
    assert H<0
    out={}
    for j in js:
        c=1+P-z*(2**(25-j)-2)-u*2**(25-j)*Q(641 if j==18 else 630,1000)
        assert c>0
        out[j]=c*Q(20,17)-H*(b*B/A)**12/(1<<j)
    return out

def low_test():
    w=params.BI
    r=params.G
    assert len(w)==len(r) and min(w)>0
    mom=[]
    for (a,f,p,v),x in zip(r,w):
        best=0
        for t in [1,1+Q('.735')/24]:
            for pi in (A,B):best=max(best,t*t+((f*t-2*pi)/a)**2)
        best+=(1+(f/a)**2)*Q('.546')/24
        assert 2*v*best**6*((a*a+f*f)/(8*A*A))**12<=Q(116*x,10**10)
        mom.append((Q(x,sum(w)),(a*a+f*f)/(8*a)))
    ub=e_bounds(params.E0,mom,2,(0,2,4),False)
    ub.update(e_bounds(params.E8,mom,2,(6,8),False))
    hi=max(v*2**(i//2) for i,v in ub.items())*Q(116*sum(w),10**10)
    lo=bound_below(params.Y,0,r,Q('.871'))
    assert lo>Q('.14193')-2000*ETA and hi<Q('.136')
    print("Low comparison (millionths)",int(lo*10**6),1+int(hi*10**6),flush=True)

def upper_tables():
    import re
    tables={i:[] for i in (10,12,14,16,18)}
    high=[(params.EH0,'1.83',{10:'0.158'}),(params.EH1,'2.11',{10:'0.062'}),
          (params.EH2,'1.60',{12:'0.434',14:'0.275',16:'0.254'})]
    # Plain data only. Recompute every bound instead of calling auxiliary().
    body=Path(params.__file__).read_text(encoding='utf-8').split('def auxiliary():')[1].split('assert [')[0]
    d=re.findall(r'coeff\("""(.*?)"""\),F\("([\d.]+)"\),\{18:(\d+)\}',body,re.S)
    assert len(d)==8
    high.extend((list(map(Q,y.split())),t,{18:Q(int(v),10000)}) for y,t,v in d)
    for y,st,targets in high:
        t=Q(st);b=Q(5,2) if 18 in targets else Q(2)
        upper=e_bounds(y,[(1,t)],b,targets,True)
        for j,val in targets.items():
            assert Q(2**(j//2),2048)*upper[j]<Q(val)
            tables[j].append((t,Q(val)))
    return tables

def grow(j,t,table):
    k=Q(2**(j//2),2048)*Q(20,17)
    u=Q(641 if j==18 else 630,1000)*2**(25-j)
    z=2**(25-j)-2-u
    vals=[]
    for s,v in table[j]:
        if s>t:continue
        if j==10:
            vals.append((k+(v-k)*single(4*(s-t))).upper())
        else:
            c=single(8*(s-t))
            b=k*(1+u*single(-4*t)+z*single(-16*t/3))
            d=k*(1+u*single(-4*s)+z*single(-16*s/3))
            vals.append((b+c*(v-d)).upper())
    return min(vals)

def fit(a,f,t,b,c,d):
    # Check the two inequalities by expanding the exponent of the
    # quadratic on symmetric intervals. Pi is enclosed before squaring.
    assert a>0 and f>0 and t>0 and min(c,d)>=0
    pi=num(A)
    pi=Box(pi.c,pi.e+up(S,10**15))
    def part(l,r):
        x=segment(l,r);m=(l+r)/2;h=(r-l)/2
        v=4*h*(c+2*m*d);w=4*d*h*h
        if max(abs(v),abs(w))>2:return part(l,m)+part(m,r)
        a0=single(4*(b+m*(c+m*d)))
        a1=series(-1,1,v)
        zz=series(-1,1,w)
        co=[0]*(2*len(zz.c)-1);co[0::2]=zz.c
        E=a0*a1*Box(co,zz.e)
        F=(1+x)**2+((f*(1+x)-2*pi)/a)**2
        return certify(E*F-1)+certify(E*pi**4-(2*a*t)**2*F)
    return part(Q('-.51'),Q('.75'))

def high_test(idx,table):
    ends=list(map(Q,['0','.03','.045','.058','.08'] if idx<8 else
                         ['0','.011','.019','.03','.042','.056','.08']))
    j=idx//2 if idx<8 else idx-8
    T,H,rows,adjust,y,g=getattr(params,'part%d'%idx)()
    assert g==ends[j]
    s=ends[j+1]/8
    assert (T+22*s)**2>4*s*(23-22*s)
    assert 0<s<=Q('.01') and Q('.3')<=T<=Q('.735')
    c=Q(13,10)
    assert (1+(T+s)/23)**2*Q('1.185')<(1-s)**2*c
    k=23+T+s
    assert Q(1,23)-c/k+Q(11,288)>0 and 48*(T+24*s)<4*k
    assert 12*(4*s+2*s*Q('.3')-108*s*s)+Q('.045')<H
    for z in (Q('.3'),T):
        v=12*(s*s+(z+s)**2/23+c*(4*s-(z+24*s)**2/k))
        assert v+z*z/2<H and v+11*z*z/24<Q('.546')
    expected=([10,12] if idx%2==0 else [14,16]) if idx<8 else [18]
    assert sorted(adjust)==expected
    hi=0
    for d in expected:
        assert len(adjust[d])==len(rows)>0
        v=0
        for (a,f,p,w),(t,b,C,D) in zip(rows,adjust[d]):
            fit(a,f,t,b,C,D)
            v+=w*grow(d,t,table)*single(24*b+T*C+H*D).upper()
        hi=max(hi,v*(B/A)**12)
    lo=bound_below(y,g,rows,Q('.872' if idx<2 else '.881'))
    x,z=params.TABLE[idx]
    assert hi<Q(z,10**5) and lo>Q(x,10**5)-2000*ETA and x-z>=563
    print('Case',idx,'bounds in millionths',int(lo*10**6),1+int(hi*10**6),flush=True)

def audit(extra=Q(0)):
    global ETA,DIL,KNOT
    ETA=extra
    DIL=1+25*ETA/2
    KNOT=4+DIL/3
    assert ETA in (Q(0),Q(1,10**6))
    weight.cache_clear()
    if not __debug__:raise RuntimeError("Run with assertions")
    start=perf_counter()
    def atan(x,n):return sum(Q((-1)**i,(2*i+1)*x**(2*i+1)) for i in range(n))
    assert A<4*(atan(2,34)+atan(3,34)) and 4*(atan(2,35)+atan(3,35))<B
    angle_density()
    density_comparisons()
    low_test()
    table=upper_tables()
    for j in range(14):high_test(j,table)
    print("Second radial calculation passed in",round(perf_counter()-start,2),"seconds")

if __name__=="__main__":audit()
