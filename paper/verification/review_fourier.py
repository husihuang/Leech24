"""Independent checks of the scalar inequalities accompanying the Gaussian transforms.
No code from the analytic verifier is executed: a whitelisted AST reader gets raw input only.
Every comparison uses integers or rational numbers. Keep assertions enabled.
"""
import ast
from fractions import Fraction as Q
from math import comb, factorial, lcm, isqrt
from functools import cache, lru_cache
from pathlib import Path
from time import perf_counter

if not __debug__:
    raise RuntimeError("Enable assertions")

P0=Q("3.141592653589793")
P1=Q("3.141592653589794")
ETA=Q(1,10**6)
S=1<<752
MAXF=56
C0=2*(2**24-1)

def top(a,b):return -((-a)//b)
def qceil(x):return top(x.numerator,x.denominator)
def norm(v):return abs(v[0])+2*sum(abs(x) for x in v[1:])

def poly_int(v):
    w=list(map(Q,v))
    d=lcm(*(x.denominator for x in w))
    return [x.numerator*(d//x.denominator) for x in w],d

def terms(re,im,n):
    # Integers representing exp((re+i im)z). On the unit circle the
    # coefficient l1 absolute error in units 1/S is at most E.
    (a,b),d=poly_int([re,im])
    h=abs(a)+abs(b)
    assert h<=2*d and 2*h<=(n+2)*d
    x,y=S,0
    A,B=[x],[y]
    r=0
    e=top(2*S*h**(n+1),factorial(n+1)*d**(n+1))
    for j in range(1,n+1):
        x,y=(a*x-b*y)//(d*j),(a*y+b*x)//(d*j)
        r=2+top(h*r,d*j)
        e+=r
        A.append(x)
        B.append(y)
    return A,B,e

@lru_cache(maxsize=512)
def center(re,im=0):
    # exp(re+i im), absolute error for the sum of both components.
    h=1
    while abs(re)+abs(im)>h:h*=2
    a,b,e=terms(Q(re,h),Q(im,h),150)
    x,y=sum(a),sum(b)
    while h>1:
        e=2+top((2*(abs(x)+abs(y))+e)*e,S)
        x,y=(x*x-y*y)//S,2*x*y//S
        h//=2
    return x,y,e

def expbound(t,up):
    x,_,e=center(t)
    return Q(x+(e if up else -e),S)

@lru_cache(maxsize=256)
def frequencies(a,b):
    # exp((a+i b) cos(theta))=exp(z u) exp(z^-1 u), u=(a+i b)/2.
    # The Fourier coefficients are symmetric. Keep frequencies <=MAXF.
    X,Y,e=terms(Q(a,2),Q(b,2),94)
    E=top(e*(e+2*sum(map(abs,X+Y))),S)
    A,B=[],[]
    for k in range(len(X)):
        x=sum(X[i]*X[i+k]-Y[i]*Y[i+k] for i in range(len(X)-k))//S
        y=sum(X[i]*Y[i+k]+Y[i]*X[i+k] for i in range(len(X)-k))//S
        E+=2 if k==0 else 4
        if k>MAXF:
            E+=2*(abs(x)+abs(y))
        else:
            A.append(x)
            B.append(y)
    return A,B,E

def cosine(l,h,a,b=0,ph=0):
    # Re exp(a*q + i(b*q + ph)), q=(l+h)/2+(h-l)cos(theta)/2.
    m=(l+h)/2
    u=(h-l)/2
    A,B,e=frequencies(a*u,b*u)
    x,y,E=center(a*m,b*m+ph)
    r=top((abs(x)+abs(y))*e+(norm(A)+norm(B)+e)*E,S)
    return Wave([(x*v-y*w)//S for v,w in zip(A,B)],r+2*len(A)-1)

class Wave:
    # sum_i a[abs(i)] z^i / S up to absolute error e/S, |z|=1.
    __slots__=('a','e')
    def __init__(self,a,e):
        while len(a)>1 and not a[-1]:a.pop()
        self.a=a
        self.e=e
    def __add__(x,y):
        if not isinstance(y,Wave): y=const(y)
        a,b=x.a,y.a
        if len(a)<len(b):a,b=b,a
        return Wave([a[i]+v for i,v in enumerate(b)]+a[len(b):],x.e+y.e)
    __radd__=__add__
    def __neg__(x):return Wave([-a for a in x.a],x.e)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return y+(-x)
    def __mul__(x,y):
        if not isinstance(y,Wave):
            a,b=y.numerator,y.denominator
            return Wave([z*a//b for z in x.a],top(x.e*abs(a),b)+(2*len(x.a)-1)*(b!=1))
        if len(x.a)<len(y.a):x,y=y,x
        err=top(x.e*(norm(y.a)+y.e)+y.e*norm(x.a),S)
        a,b=x.a,y.a
        m,n=len(a)-1,len(b)-1
        # Multiplication of symmetric Laurent polynomials by convolution.
        c=[v*b[0] for v in a]+[0]*n
        for j,v in enumerate(b[1:],1):
            if not v:continue
            for i,w in enumerate(a):
                if w:
                    t=v*w
                    c[i+j]+=t
                    if i: c[abs(i-j)]+=t
                    if i==j:c[0]+=t
        err+=2*top(sum(abs(t) for t in c[MAXF+1:]),S)
        c=[u//S for u in c[:MAXF+1]]
        return Wave(c,err+2*len(c)-1)
    __rmul__=__mul__
    def __truediv__(x,y):return x*Q(1,y)
    def __pow__(x,n):
        assert type(n)==int and n>0
        if n==1:return x
        s=x**(n//2)
        v=s*s
        return v*x if n%2 else v
    def passed(self):
        v=self.a
        c=v[0]-self.e
        t=2*sum(abs(x) for x in v[1:])
        if c>t:return True
        if c<=0:return False
        # Test in the rational parameter r>=0, cos(theta)=(r-1)/(r+1).
        # Drop a frequency tail only after charging its entire absolute sum.
        for d in (7,15,31,MAXF):
            d=min(d,len(v)-1)
            w=c-2*sum(abs(x) for x in v[d+1:])
            if w>0:
                p=[w*x for x in basis(d)[0]]
                for i in range(1,d+1):
                    a=v[i]
                    p=[u+a*j for u,j in zip(p,basis(d)[i])]
                if ray_sign(p,depth=8):return True
            if d==len(v)-1:break
        return False

@cache
def basis(n):
    # Re[(sqrt(r)+i)^(2k)]*(1+r)^(n-k) gives (1+r)^n cos(k theta).
    A=[[comb(n,i) for i in range(n+1)]]
    for k in range(1,n+1):
        p=[0]*(n+1)
        for j in range(k+1):
            a=2*(-1)**(k-j)*comb(2*k,2*j)
            for i in range(n-k+1):p[i+j]+=a*comb(n-k,i)
        A.append(p)
    return A

def shift1(p):
    # P(2t+1).
    u=p[:]
    for j in range(len(u)-2,-1,-1):
        for i in range(j,len(u)-1):
            u[i]+=u[i+1]
    return [v<<i for i,v in enumerate(u)]

def ray_sign(p,depth=24):
    # Divide [0,infinity] at 1. The right test is P(2t+1). The left
    # test is (2t+1)^d P(1/(2t+1)). Both changes have positive factors.
    if p[0]<=0 or p[-1]<=0:return False
    if min(p)>=0:return True
    if depth<=0 or sum(p)<=0:return False
    return ray_sign(shift1(p),depth-1) and ray_sign(shift1(p[::-1]),depth-1)

def const(a):
    t=Q(a)*S
    return Wave([t.numerator//t.denominator],int(t.denominator>1))

def var(l,h):
    # Two equal coefficients (h-l)/4 at frequencies +-1.
    t=const((h-l)/4)
    return const((l+h)/2)+Wave([0,t.a[0]],2*t.e)

def lag(c,sgn):
    # L_m^{11}(2*p0*x)=sum_j (-2*p0*x)^j/j!*binom(m+11,m-j).
    assert sgn in (-1,1)
    a=[sum(c[m]*sgn**m*comb(11+m,m-j) for m in range(j,len(c)))*
        (-2*P0)**j/factorial(j) for j in range(len(c))]
    return poly_int(a)

def values(poly,l,h):
    # Evaluate the exact Laurent coefficients over one common denominator.
    a,d=poly
    (u,v),q=poly_int([(l+h)/2,(h-l)/4])
    z=[a[-1]]
    g=1
    for y in reversed(a[:-1]):
        g*=q
        w=[u*t for t in z]+[0]
        for j,b in enumerate(z):
            t=b*v
            w[j+1]+=t
            if j:w[j-1]+=t
            if j==1:w[0]+=t
        w[0]+=g*y
        z=w
    D=g*d
    e=top(2*S*sum(abs(x) for x in z[MAXF+1:]),D)
    x=[z0*S//D for z0 in z[:MAXF+1]]
    return Wave(x,e+2*len(x)-1)

def positive_ray(poly,low,neg=False,offset=0):
    v,d=poly
    # (x+low)^i with common denominator; map T to a long scale to
    # accelerate the projective two-child test.
    a,b=low.numerator,low.denominator
    z=[(u*(-1 if neg else 1)+(offset*d if i==0 else 0))*b**(len(v)-1-i)
       for i,u in enumerate(v)]
    for j in range(len(v)-2,-1,-1):
        for i in range(j,len(v)-1):
            z[i]+=z[i+1]*a
    # z now represents b^deg f((t+a)/b). Replace t by 32*b*t.
    assert ray_sign([s*(32*b)**j for j,s in enumerate(z)],depth=70)

def origin(poly):
    return Q(poly[0][0],poly[1])

def load_tables():
    # Only constants in known data fields; never import or run the source.
    src=(Path(__file__).resolve().with_name('verify_analytic.py')).read_text(encoding='utf-8-sig')
    ns=ast.parse(src).body
    funcs={x.name:x.body for x in ns if isinstance(x,ast.FunctionDef)}
    def value(body,name):
        hits=[s.value for s in body if isinstance(s,ast.Assign)
              and len(s.targets)==1 and ast.unparse(s.targets[0])==name]
        assert len(hits)==1
        return hits[0]
    def lit(n):
        t=ast.literal_eval(n)
        assert type(t) in (str,int,dict,list)
        return t
    def split(s):return tuple(Q(t) for t in s.split())
    def call(n,f='coeff'):
        assert isinstance(n,ast.Call) and ast.unparse(n.func)==f and len(n.args)==1
        arg=lit(n.args[0])
        return split(arg) if f=='coeff' else Q(arg)
    def lines(n):
        assert isinstance(n,ast.ListComp) and len(n.generators)==1
        it=n.generators[0].iter
        assert isinstance(it,ast.Call) and it.func.attr=='splitlines'
        z=tuple(split(v) for v in lit(it.func.value).splitlines())
        assert z and all(len(row)==4 for row in z)
        return z
    A=split(lit(value(ns,'ANGLE')))
    D=[(call(g,'F'),call(u,'F'),call(y)) for g,u,y in (n.elts for n in value(ns,'DENS').elts)]
    E=[call(value(ns,s)) for s in ('E0','E8','EH0','EH1','EH2')]
    E18=[(call(y),call(t,'F'),lit(u)[18]) for y,t,u in (n.elts for n in value(funcs['auxiliary'],'data').elts)]
    bi=tuple(lit(value(ns,'BI')))
    tests=[(lines(value(ns,'G')),call(value(ns,'Y')),Q(0),{},(Q('.735'),Q('.562')))]
    for i in range(14):
        f=funcs['part'+str(i)]
        fits=value(f,'fits')
        fit={lit(k):lines(r) for k,r in zip(fits.keys,fits.values)}
        assert len(fit)==len(fits.keys)
        tests.append((lines(value(f,'G')),call(value(f,'Y')),call(value(f,'gap'),'F'),fit,call(value(f,'(T, H)'))))
    return A,D,E,E18,bi,tests


def positive(p,l,r,test,depth=0):
    # Recompute every approximation after splitting. Both ends are included.
    if test(l,r):return 1
    assert depth<22,(p,l,r)
    m=(l+r)/2
    return positive(p,l,m,test,depth+1)+positive(p,m,r,test,depth+1)

def log_pair(x):
    # 2 atanh((x-1)/(x+1)).
    t=(x-1)/(x+1)
    assert 0<t<Q(1,4)
    y=2*sum(t**i/i for i in range(1,71,2))
    return y,y+2*t**71/(71*(1-t*t))

def edge_test(diff,den,l,h,weight,eta):
    # Pass a lower-test function for (g_*-P exp(-p0 q)-D_g)*den.
    q=var(l,h)
    scale=1+25*eta/2
    x=(q/4-1)/scale
    d=x-Q(1,24)
    m=Q('.7435')
    a=Q('16.5')
    u=m+a*d
    w=Q(1,96)+3*x*x/4
    z=Q('.17')
    t=Q('4.8561')
    p=Q(23,2)
    s=1+Q('.56')*x
    e=Q('9.9')*d*d
    assert not l<4+scale/3<h
    f=(x-Q(1,12))**2 if l>=4+scale/3 else const(0)
    sj=-t*Q('.18')*e+z*a*(2*f+8*d*d/23)*s
    c=96*Q('.07')*w
    Z=c*s*s
    zg=t*e*s*c+z*(2*(23*m-a*d)*f-4*u*d*d/23)*Z-sj*sj
    v=((1+p*m+(p+1)*Q('16.218')*d-p*a*Q('.9787')*d*d)*Z-zg)/(p+1)
    if (-v).passed():return True
    gamma=weight*Q('.650353')*scale**12/(600*Q('321.1342')*(1+1000*eta))
    # diff is known positive. An odd power is valid on both signs of V.
    return ((diff*Z)**2*(u*Z)**23 - den*den*(q/2)*(v**25)*(gamma**2)).passed()

def cones(A):
    p=lag(A,1)
    dual=lag(A,-1)
    positive_ray(p,4,True)
    positive_ray(dual,0)
    t=Q('4.8561')
    for eta,target in [(Q(0),Q('1.17582')),(ETA,Q(20,17))]:
        def test(l,r):
            a=-values(p,l,r)*cosine(l,r,-P0)
            return a.passed() and edge_test(a,1,l,r,1,eta)
        br=sorted({Q(j,8) for j in range(32,65)}|{4+(1+25*eta/2)/3,8+4*eta})
        size=sum(positive('angle',l,h,test) for l,h in zip(br,br[1:]))
        f=1+1000*eta
        w=1-t*log_pair(Q('1.282678')/target)[1]-1000*eta
        assert w*target>f*(origin(p)-origin(dual)/target)
        assert w+t>f*origin(dual)/target**2
        assert origin(dual)>0
        print('Angle-weight segments',eta,size,flush=True)

def transfer(c):
    assert len(c)==6 and c[2]<=0 and c[5]<=0
    for n in range(25):
        z=24-n
        for d,u in [(2,0),(1,1),(1,0)]:
            for v in [0,Q(u,3),u,3*u,3]:
                y=sum(comb(n,j)*comb(z,4-j)*max(0,u-Q(4-j,j)*v) for j in range(1,4))+comb(n,4)
                b=(n,n*u,72+n*u-z*v,1,2-d,-y)
                assert sum(t*a for t,a in zip(c,b))>=0

def prices(y,g,q,m):
    u=(m-8)/g
    t=(q-8)/g
    assert abs(u)>=1
    if u>=1:
        b=[int(u<2),2-t if u<2 else 0,5-t if u<5 else 0,0,0,0]
    elif u>-2:
        b=[0,0,0,1,2+t,0]
    else:
        b=[0,0,-24*(5+t) if u>-5 else 0,0,0,-4048 if u>-4 else 0]
    return sum(a*k for a,k in zip(y[91:97],b))/10**8

def comparison(y,g,gaussian=(),rho=None):
    w=bool(gaussian)
    assert len(y)==91+6*bool(g)+w and y[70]<0 and max(y[71:91])<=0
    assert not w or y[-1]>0
    if g:transfer(y[91:97])
    p=lag(y[:70],1)
    dual=lag(y[:70],-1)
    positive_ray(dual,Q('2.56'))
    positive_ray(p,48 if w else 10,True)
    assert origin(dual)>0
    terms=[(-a/2,f/2,phi,k*(a/(2*P0))**12) for a,f,phi,k in gaussian]
    cnt=0
    def test(l,h):
        m=(l+h)/2
        q=var(l,h)
        # Assemble the original, unscaled functions on the q-axis.
        U=-values(p,l,h)*cosine(l,h,-P0)-y[70]*chosen
        for a,b,phase,c in terms:
            U+=c*cosine(l,h,a,b,phase)
        if g:
            U-=prices(y,g,q,m)
        den=1
        if 6<=m<=10:
            t=q/8-1
            den=1+2*t
            ds=(q-8) if m>=8 else (8-q)
            mod=0
            for j in range(1,21):
                u=j-10*abs(m-8)
                if u>0:
                    mod+=-y[70+j]*(1 if u>=1 else (j-10*ds))
            U=U*den+(mod/10**8 if isinstance(mod,Wave) else Q(mod,10**8))*((1-24*chosen)*den-23*t*t)
        if not U.passed():return False
        if w and chosen:
            if h<=8 and not edge_test(U,den,l,h,y[-1],Q(0)):return False
            if not edge_test(U,den,l,h,y[-1],ETA):return False
        return True

    br={Q(i,10) for i in range(60,101)}|{Q(i,8) for i in range(32,49)}
    if w:br.update([Q(13,3),4+(1+25*ETA/2)/3]+[Q(i) for i in range(10,49)])
    if g:
        for i in range(-5,6):br.add(8+i*g)
    br=sorted(br)
    spans=[(l,r,int(r<=8)) for l,r in zip(br,br[1:]) if not g or l>=8+g or r<=8-g]
    if not g:
        spans.append((Q(8),8+4*ETA,1))
    for l,r,chosen in spans:
        cnt+=positive('L radial',l,r,test)
    print('L radial',len(spans),'intervals,',cnt,'pieces',flush=True)
    if not w:return (origin(p)-y[70]*C0)/origin(dual)
    v=0
    for a,b,phi,c in terms:
        x,_,e=center(0,phi)
        v+=Q(x-e,S)*c
    assert 4*P0*P0*Q('2.56')>100 and 5**24<2**56
    assert all(k>0 and a>Q(1,2) and f>0 for a,f,ph,k in gaussian)
    tail=2*sum(k*(2*a*P1/P0)**12*expbound(12-24*a,True) for a,f,ph,k in gaussian)
    assert tail<Q(1,10**5)
    assert rho in (Q('.871'),Q('.872'),Q('.881'))
    t=Q('4.8561')
    lo,hi=log_pair(Q('1.282678')*rho)
    lowW=1-t*hi
    topW=1-t*lo
    A=(2*lowW+t)/rho
    B=(topW+t)/rho**2
    assert v-origin(p)+C0*y[70]+A*y[-1]>0
    B7={Q('.871'):70097260,Q('.872'):69863299,Q('.881'):67800753}[rho]
    exact=origin(dual)-B*y[-1]-tail
    perturbed=exact-2000*ETA*y[-1]
    rounded=origin(dual)-Q(B7,10**7)*y[-1]-tail
    return exact,perturbed,rounded


ETAB={10:[('1.83','.158'),('2.11','.062')],
      12:[('1.60','.434')],14:[('1.60','.275')],16:[('1.60','.254')],
      18:[('1.27','.6379'),('1.33','.5327'),('1.38','.4722'),('1.42','.4362'),
          ('1.46','.4081'),('1.50','.3862'),('1.54','.3688'),('1.58','.3551')]}
ETAB={j:[(Q(t),Q(h)) for t,h in s] for j,s in ETAB.items()}

def counts(j):
    c=2*((1<<(24-j))-1)
    L=Q(641 if j==18 else 630,1000)*(c+2)
    # Both alternatives in the combinatorial argument.
    m=1<<(24-j)
    assert max(m//2+4,5*m//8+1)*2<=L<c
    return c,L

def e_kernel(y,js,b,mix):
    assert min(x for t,x in mix)>0 and sum(x for t,x in mix)==1
    assert all(b*t>P0 for t,x in mix)
    p,h=lag(y[:40],1),lag(y[:40],-1)
    assert len(y) in (41,42) and origin(h)<0
    z,v=(y[40],0) if len(y)==41 else y[40:]
    assert v<=0
    positive_ray(h,b*Q('.64'))
    positive_ray(p,38,True,-1)
    br=sorted({4/b,8/b,Q(16,3)/b,Q(38)}|{Q(i,2) for i in range(1,76) if Q(i,2)>4/b})
    pieces=0
    def test(l,r):
        d=-values(p,l,r)*cosine(l,r,-P0)-z*chosen
        if r*b<=Q(16,3):d-=v
        for t,a in mix:
            d-=a*cosine(l,r,-b*t)
        return d.passed()
    for l,r,chosen in [(x,x1,int(x1*b<=8)) for x,x1 in zip(br,br[1:])]+[(8/b,(8+4*ETA)/b,1)]:
        pieces+=positive('E comparison',l,r,test)
    result={}
    for j in js:
        c,L=counts(j)
        u=1+origin(p)-z*c-v*L
        assert u>0
        result[j]=u/Q('.85')-(b*P1/P0)**12*origin(h)/(1<<j)
    return result,pieces

def upper_tables(E,E18,bi,gs):
    assert len(gs)==len(bi) and all(type(t)==int and t>0 for t in bi)
    mix=[]
    for i,(a,f,ph,w) in enumerate(gs):
        assert min(w,a,f)>0
        r=1+(f/a)**2
        u=max(x*x+((f*x-2*pi)/a)**2 for pi in [P0,P1] for x in [Q(1),1+Q('.735')/24])
        bound=2*w*((a*a+f*f)/(8*P0*P0))**12*(u+r*Q('.546')/24)**6
        assert bound<=Q('1.16')*bi[i]/10**8
        mix.append(((a*a+f*f)/(8*a),Q(bi[i],sum(bi))))
    segments=0
    lows={}
    for js,y in [([0,2,4],E[0]),([6,8],E[1])]:
        R,n=e_kernel(y,js,Q(2),mix)
        segments+=n
        for j in js:
            lows[j]=R[j]*(1<<(j//2))*Q('1.16')*sum(bi)/10**8
    assert max(lows.values())<Q('.1360')
    used=set()
    def high(js,y,b,t):
        R,n=e_kernel(y,js,b,[(t,Q(1))])
        for j in js:
            U=dict(ETAB[j])[t]
            assert R[j]*Q(1<<(j//2),2048)<U
            used.add((j,t))
        return n
    segments+=high([10],E[2],Q(2),Q('1.83'))
    segments+=high([10],E[3],Q(2),Q('2.11'))
    segments+=high([12,14,16],E[4],Q(2),Q('1.60'))
    for y,t,q in E18:
        assert dict(ETAB[18])[t]==Q(q,10000)
        segments+=high([18],y,Q(5,2),t)
    assert used=={(j,t) for j in ETAB for t,_ in ETAB[j]}
    print('E bounds, total pieces',segments,flush=True)
    return max(lows.values())

@cache
def growth(j,t):
    h=Q(1<<(j//2),2048)/Q('.85')
    c,L=counts(j)
    w=[(Q(0),Q(1))]
    rate=4 if j==10 else 8
    if j!=10:w.extend([(Q(4),L),(Q(16,3),c-L)])
    bounds=[]
    for s,b in ETAB[j]:
        if s>t:continue
        delta=t-s
        # Write the upper bound as a sum of positive and negative multiples
        # of exponentials, then take outward enclosures term by term.
        x=b*expbound(-rate*delta,True)
        for d,r in w:
            assert r>0
            x+=h*r*(expbound(-d*t,True)-expbound(-d*s-rate*delta,False))
        bounds.append(x)
    assert bounds and min(bounds)>0
    return min(bounds)

def parab(quad,l,h):
    a,b,c=quad
    z=[a+t*(b+t*c) for t in [l,h]]
    if c and l<-b/(2*c)<h:
        z.append(a-b*b/(4*c))
    return min(z),max(z)

@cache
def fit(a,f,t,b,c,d):
    assert 1<a<=4 and 0<f<=8 and t>0 and min(c,d)>=0
    eps=Q(1,10**12)
    assert Q(7,4)*f+2*P1<21 and 84*(P1-P0)<eps
    r=1+(f/a)**2
    s=2+2*f*(f-2*P0)/a**2
    u=1+((f-2*P0)/a)**2
    assert parab((u,s,r),Q('-.51'),Q('.75'))[0]>eps
    target=(2*a*t/(P0*P0))**2
    # Check exp(4B) F_- and exp(4B)/F_+ by the signs of their derivatives,
    # using rigorous exponential lower values only at rational arguments.
    def test(l,h,sgn):
        F=(u-sgn*eps,s,r)
        L,H=parab(F,l,h)
        assert L>0
        dL,dH=4*(c+2*d*l),4*(c+2*d*h)
        g=[e*v for e in (dL,dH) for v in (L,H)]
        k=[sgn*(s+2*r*v) for v in (l,h)]
        if min(g)+min(k)>=0:
            h=l
        elif max(g)+max(k)<=0:
            l=h
        if h==l:L=H=F[0]+l*(s+l*r)
        e=expbound(4*parab((b,c,d),l,h)[0],False)
        return e*L>1 if sgn>0 else e>target*H
    return sum(positive('fit',Q('-.51'),Q('.75'),lambda l,h:test(l,h,sg)) for sg in (-1,1))

def upper_bound(G,fits,T,B):
    upper=[]
    size=0
    for j,rows in fits.items():
        assert len(G)==len(rows)
        cost=0
        for (a,f,phase,w),(t,b,c,d) in zip(G,rows):
            assert w>0
            size+=fit(a,f,t,b,c,d)
            cost+=w*growth(j,t)*expbound(24*b+T*c+B*d,True)
        upper.append(cost*(P1/P0)**12)
    return max(upper),size


TABLE=(
 (14193,13600),(22320,16302),(33366,28747),(21835,16796),(22765,17866),
 (22700,15791),(27487,19415),(29086,18058),(34512,22243),(26729,25680),
 (16310,15634),(14747,14184),(16452,15202),(19032,16379),(25200,19921))
DENS_UP=(957061,936536,916775,897740,879394,861705,844640)
PAR1=((0,30,504,265),(30,45,594,368),(45,58,655,446),(58,80,735,562))
PAR2=((0,11,326,119),(11,19,415,179),(19,30,504,264),
      (30,42,578,347),(42,56,646,433),(56,80,735,562))


def coarse_density():
    # Work in z = p0*x. The normalized transform maps z^m to m! L_m^11(z).
    # We impose the roots on the signed polynomial first and take the kernel
    # of the 18 homogeneous conditions on the other side.
    r=[P0*(4+2*i+Q(max(0,i-3)**2,8)) for i in range(9)]
    def factor(v,t):
        a,b=t.numerator,t.denominator
        return [-a*y+b*x for x,y in zip([0]+v,v+[0])]
    def transform(v):
        return [(-1)**i*sum(v[j]*comb(j+11,j-i)*(factorial(j)//factorial(i))
               for j in range(i,len(v))) for i in range(len(v))]
    def at(v,t):
        n=len(v)-1
        return sum(x*t.numerator**i*t.denominator**(n-i) for i,x in enumerate(v))
    def divroot(v,r):
        # Divide by z-r over Q.
        z=[Q(v[-1])]
        for x in reversed(v[1:-1]):z.append(x+z[-1]*r)
        assert v[0]==-z[-1]*r
        return z[::-1]
    p=[-1]
    for i,t in enumerate(r):
        p=factor(p,t)
        if i:p=factor(p,t)
    c=[[0]*i+p+[0]*(18-i) for i in range(19)]
    h=[transform(v) for v in c]
    assert all(transform(y)==x for x,y in zip(c,h))
    rows=[]
    for t in r:
        rows.append([at(v,t) for v in h])
        rows.append([at([j*v[j] for j in range(1,len(v))],t) for v in h])
    M=[x[:] for x in rows]
    d=1
    for i in range(18):
        k=next(k for k in range(i,18) if M[k][i])
        M[k],M[i]=M[i],M[k]
        for j in range(i+1,18):
            for l in range(i+1,19):
                a,b=divmod(M[j][l]*M[i][i]-M[j][i]*M[i][l],d)
                assert not b
                M[j][l]=a
        d=M[i][i]
    x=[0]*18+[d]
    for i in reversed(range(18)):
        x[i],u=divmod(-sum(M[i][k]*x[k] for k in range(i+1,19)),M[i][i])
        assert not u
    if x[0]<0:x=[-y for y in x]
    assert all(sum(a*b for a,b in zip(row,x))==0 for row in rows)
    def combine(v):
        return [sum(x[i]*v[i][k] for i in range(19)) for k in range(36)]
    y,z=combine(c),combine(h)
    assert transform(y)==z and transform(z)==y
    assert 0<y[0]<Q('1.005699')*z[0]
    print('Density ratio, ceiling in millionths',top(10**6*y[0],z[0]))
    for i,t in enumerate(r):
        y=divroot(y,t)
        if i:y=divroot(y,t)
        z=divroot(divroot(z,t),t)
    def sign(v,t):
        return min(sum(x*comb(j,i)*t**(j-i) for j,x in enumerate(v) if j>=i)
                   for i in range(len(v)))
    assert sign([-a for a in y],4*P0)>0 and sign(z,Q('2.56')*P0)>0
    print('Direct monomial Fourier calculation passed',flush=True)


def frame():
    # Check the relaxed endpoint directly. No comparison with the
    # unperturbed discriminant and no error budget for the positive part.
    s=Q('.01')
    c=ETA/2
    S=s+c
    d=Q('.74')
    z=Q('.210014')
    assert (4*s+8*c)/(1-46*c)<4*s+11*c<(z-s)**2
    assert 23*(4*s+11*c)<Q('.96')**2
    assert 2*z+z**2<1 and z**2/(1+z)<Q('.0365')
    assert z/(1+2*z)<Q('.148')
    a=12+d/(2*(1+z))
    b=12+d/2
    assert Q(1,2)+2*s-2*s*s+4*S*S<Q('.521')
    assert -(2*s-2*s*s+8*S*S)*a+24*s*s-4*S+d*z*(1-z)/(1+z)<-Q('.189')
    assert (4*S-24*s*s)*b+4*S*S*b*b+d*(d-2)<-Q('.406')
    assert 12*d==Q('8.88')
    p=Q('1.7649')
    assert (Q(1,20)+2*s-2*s*s)/(4*S)+2*S>p
    assert (-Q('.148')/20-Q(23,1600)+24*s*s)/(4*S)-1-2*S*b>-Q('1.732')
    assert (1+z)/(1+2*z)/(4*S)>Q('21.3')
    for w in (Q(0),Q('.0365')):
        l=-Q('1.732')+Q('21.3')*w
        C=p*p-Q('.521')
        D=(2*p*l+Q('.189'))**2-4*C*(l*l+Q('.406')-Q('8.88')*w)
        assert C>0 and l<0 and D<-4*C*Q('.018')
        assert -Q('.406')+Q('8.88')*w<-Q('.018')
    assert 4*s+11*c<4*Q('.101')**2
    assert Q('.5')-12*c>Q('.49') and (Q('.99')+Q('.49')-12*c)/2-Q('.101')>Q('.49')
    z0=Q('.185')
    assert (z0+s)**2/(1+z0)+88*s*s/(1+s)>4*S
    assert 2*(z0+s)/(1+z0)+176*s<4
    assert (1+z0)*4*(1+c/Q('.00001'))<5 and (1+z0)*4*S<Q('.048')
    # Increasing endpoint T(s), also for c=0.
    assert 23-44*s-21*c>22 and S*(23+c)<1
    for lo,r,T,B in PAR1+PAR2:
        x=Q(r,8000)
        T=Q(T,1000)
        B=Q(B,1000)
        assert (T+22*x-2*c)**2>4*(x+c)*(23-22*x+c)
        assert T<=Q('.735') and B<=Q('.562')<Q('.75')**2
        # Tighter bound on the second-order remainder than the main proof.
        a=Q('1.30')
        den=23+T+x
        assert (1+(T+x)/23)**2*(1+z0)<a*(1-x)**2
        assert 4>216*x and 4*den>48*(T+24*x)
        for h,L in [(Q(1,2),B),(Q(11,24),Q('.546'))]:
            assert 12*(Q(1,23)-a/den)+h>0
            u=Q('.3')
            assert 12*(4*x+2*x*u-108*x*x+5*c)+h*u*u<L
            for t in (u,T):
                e=x*x+(t+x)**2/23
                loss=4*(x+c)-(t+24*x)**2/den
                # If loss<0 there is no feasible configuration for that t.
                assert 12*(e+a*loss)+h*t*t<L
    assert 8192*Q('.85')*Q('.885')>6144
    assert 8192*Q('1.01')*(1+Q('.1632')/24)**12<10240
    for i,rho in enumerate((1010000,)+DENS_UP[:-1],2):
        x=Q(i,800)
        a=(x+c)*(23-22*x+c)
        t=2*Q(isqrt((a.numerator*10**40)//a.denominator)+1,10**20)-22*x+2*c
        assert (t+22*x-2*c)**2>=4*a
        assert 8192*Q(rho,10**6)*(1+t/24)**12<10240
    assert Q(DENS_UP[-1],10**6)<Q('.85')
    print('Direct relaxed rank, trace, variance and index upper bounds passed')

def tangents():
    A,D,E,Z,bi,tests=load_tables()
    end=[]
    for i,(gs,y,g,f,(T,H)) in enumerate(tests):
        rho=Q('.871' if i==0 else '.872' if i<=2 else '.881')
        t=Q("4.8561")
        log1,log2=log_pair(Q("1.282678")*rho)
        aa,bb={Q('.871'):(66356269,70097260),Q('.872'):(66152371,69863299),Q('.881'):(64344608,67800753)}[rho]
        a,b=Q(aa,10**7),Q(bb,10**7)
        assert a<=(2*(1-t*log2)+t)/rho and b>=(1-t*log1+t)/rho**2
        zer=0
        for A,f,ph,w in gs:
            x,_,e=center(0,ph)
            zer+=w*(A/(2*P0))**12*Q(x-e,S)
        cut=zer-origin(lag(y[:70],1))+C0*y[70]+a*y[-1]
        end.append((cut,i))
        assert cut>Q(979043,10**12)
        assert origin(lag(y[:70],-1))-b*y[-1]>Q(TABLE[i][0],100000)
    print('Smallest seven-decimal intercept in 10^-12 units, row',int(min(end)[0]*10**12),min(end)[1])

def limiting_row(gs,y,g,fits,t,h,rounded,hi):
    # Give a checkable outward rounding of each term of the printed comparison.
    assert len(gs)==8 and (g,t,h)==(Q('.019'),Q('.504'),Q('.264')) and set(fits)=={18}
    unit=10**11
    dual0=origin(lag(y[:70],-1))
    penalty=Q('6.7800753')*y[-1]
    tail=2*sum(k*(2*a*P1/P0)**12*expbound(12-24*a,True) for a,f,ph,k in gs)
    assert dual0-penalty-tail==rounded and y[-1]==Q('.1288344868173278')
    left=[int(dual0*unit),qceil(penalty*unit),qceil(tail*unit)]
    assert left==[102098747062,87350752186,130135]
    vals=[w*growth(18,v)*expbound(24*b+t*c+h*d,True)*(P1/P0)**12
          for (_,_,_,w),(v,b,c,d) in zip(gs,fits[18])]
    assert sum(vals)==hi
    right=[qceil(a*unit) for a in vals]
    assert right==[6517880743,4903582435,142257542,2529716232,
                   20372439,15581519,43468681,10847901]
    lo=left[0]-left[1]-left[2]
    assert rounded*unit>lo and hi*unit<sum(right) and lo-sum(right)==564157249
    print('j=18, g=.019, in units of 10^-11, signed as + - -',left)
    print('Eight upper contributions',right,'sum',sum(right))
    print('Printed tangent outward comparison',lo,'-',sum(right),'=',lo-sum(right))

def run():
    start=perf_counter()
    A,D,E,Z,bi,tests=load_tables()
    assert len(tests)==len(TABLE)==15 and len(D)==7
    coarse_density()
    frame()
    tangents()
    cones(A)
    for i,(g,u,y) in enumerate(D):
        assert g==Q(i+2,100) and u==Q(DENS_UP[i],10**6)
        z=comparison(y,g)
        assert z<u and qceil(z*10**6)<=DENS_UP[i]
    print('7 density upper bounds passed',flush=True)
    lo_group=upper_tables(E,Z,bi,tests[0][0])
    assert all(a[1]==b[0] for table in (PAR1,PAR2) for a,b in zip(table,table[1:]))
    assert all(table[0][0]==0 and table[-1][1]==80 for table in (PAR1,PAR2))
    best=None
    min_eta=Q(1)
    min_round=Q(1)
    for k,(gs,y,g,fits,(t,h)) in enumerate(tests):
        if k:
            if k<=8:
                l,r,ts,bs=PAR1[(k-1)//2]
                assert set(fits)==({10,12} if k%2 else {14,16})
            else:
                l,r,ts,bs=PAR2[k-9]
                assert set(fits)=={18}
            assert (g,t,h)==(Q(l,1000),Q(ts,1000),Q(bs,1000))
            hi,n=upper_bound(gs,fits,t,h)
        else:
            assert not g and not fits
            hi,n=lo_group,0
        rho=Q('.871' if k==0 else '.872' if k in (1,2) else '.881')
        lo,lower_eta,rounded=comparison(y,g,gs,rho)
        if k==11:limiting_row(gs,y,g,fits,t,h,rounded,hi)
        z,u=TABLE[k]
        assert lo>=rounded>Q(z,10**5) and lower_eta>Q(z-200,10**5)
        assert lo-hi>Q(5641,10**6) and lower_eta-hi>Q(5383,10**6)
        min_eta=min(min_eta,lower_eta-hi)
        min_round=min(min_round,rounded-hi)
        assert hi<Q(u,10**5) and z-u>=563
        gap=(lo-hi,lower_eta-hi,k)
        if best is None or gap[0]<best[0]:best=gap
        print('row',k,'bounds (millionths)',int(lo*10**6),int(lower_eta*10**6),
              qceil(hi*10**6),'fit pieces',n,flush=True)
    print('Tightest row index from 0, margins (millionths)',best[2],
          int(best[0]*10**6),int(best[1]*10**6))
    assert min_eta==best[1]
    print('Rounded tangents, margin floor in millionths',int(min_round*10**6))
    print('Laurent and derivative checks passed. Seconds',round(perf_counter()-start,2))

if __name__=='__main__':
    run()
