"""Phase and volume checks for the two Gaussian summations.
The analytic identities are proved in the text. These are diagnostics, including
a nontrivial 24-dimensional test with explicitly bounded complex error.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod
from functools import cache
if not __debug__:
    raise RuntimeError("Enable assertions")

def walsh(v):
    a=v[:]
    h=1
    while h<len(a):
        for j in range(0,len(a),2*h):
            for i in range(j,j+h):
                a[i],a[i+h]=a[i]+a[i+h],a[i]-a[i+h]
        h*=2
    return a

def codes():
    # One binary model in 24 coordinates for each dimension and radical.
    # Each radical row is a pair. Hyperbolic pairs have supports 110,011.
    t=checks=0
    for d in range(13):
        for ell in range(d%2,d+1,2):
            blocks=(d-ell)//2
            basis=[3<<(2*i) for i in range(ell)]
            for i in range(blocks):
                basis.extend((3<<(2*ell+3*i),6<<(2*ell+3*i)))
            v=[0]
            for i,x in enumerate(basis):
                assert x<1<<24 and x.bit_count()%2==0
                for j,y in enumerate(basis):
                    assert (x&y).bit_count()%2==int(i>=ell and ((i-ell)^1)==j-ell)
                v.extend([w^x for w in v])
            assert len(set(v))==len(v)==1<<d
            # Two possible shifts of D* and a nontrivial lift correction.
            for shift in (0,1):
                args=[]
                for i,x in enumerate(v):
                    h=(i&0xadb).bit_count()%2
                    e=(h+x.bit_count()//2)%2
                    u=x.bit_count()//2+shift*(x.bit_count()//2+e)
                    args.append((-1)**u)
                a=walsh(args)
                r=sum((args[1<<i]<0)<<i for i in range(ell))
                for j,z in enumerate(a):
                    assert z*z==((1<<(d+ell)) if (j^r)%(1<<ell)==0 else 0)
                assert sum(z!=0 for z in a)==1<<(d-ell)
                checks+=len(a)
            t+=1
    assert t==sum(1+d//2 for d in range(13))==49
    print('Dimension/radical models, signed Walsh coefficients',t,checks)

# Integer pair (x,y) at a fixed common scale. Products of sums are exact.
S=1<<640
def pi_floor():
    # pi/4=2 atan(1/3)+atan(1/7).
    def atan(n):
        a=sum(Q((-1)**j,n**(2*j+1)*(2*j+1)) for j in range(256))
        return a,a+Q(1,513*n**513)
    a,b=atan(3)
    c,d=atan(7)
    p=8*a+4*c
    q=8*b+4*d
    assert 3<p<q<Q(22,7) and int(p*S)==int(q*S)
    assert factorial(126)>2*S
    return int(p*S)

PI=pi_floor()

def mul(z,w):
    x,y=z
    u,v=w
    return x*u-y*v,x*v+y*u
def add(z,w):return z[0]+w[0],z[1]+w[1]
def minus(z,w):return z[0]-w[0],z[1]-w[1]
def norm(z):return abs(z[0])+abs(z[1])
def scale(t,z):return t*z[0],t*z[1]
def div(z,d):return z[0]//d,z[1]//d
def pair_sum(it):
    x=y=0
    for a,b in it:
        x+=a
        y+=b
    return x,y

@cache
def exp_pi(u,v):
    # exp(pi*(u+i v)), u<=0. Euclidean error < 2^-620.
    u,v=Q(u),Q(v)%2
    assert u<=0
    if u<=-216:return 0,0
    a=(PI*u//1024,PI*v//1024)
    assert a[0]<=0 and norm(a)<S
    t=(S,0)
    for j in range(125,0,-1):
        t=add((S,0),div(mul(t,a),S*j))
    for j in range(10):t=div(mul(t,t),S)
    return t

def product24(f):
    z=(1,0)
    for j in range(24):
        t=f(j)
        assert max(map(abs,t))<42*S
        z=mul(z,t)
    return z
D=S**24

def inputs():
    e=lambda j:tuple(int(i==j) for i in range(24))
    def v(*terms):
        return tuple(sum(Q(a)*w[i] for a,w in terms) for i in range(24))
    l=Q(1,2)
    a=v((l,e(0)),(l,e(1)),(1,e(23)))
    b=v((l,e(1)),(l,e(2)))
    r=v((l,e(3)),(l,e(4)),(1,e(23)))
    g=v((Q(1,3),e(3)),(Q(1,3),e(5)))
    def reduce(x):
        z=[int((t+l)//1) for t in x]
        y=[t-u for t,u in zip(x,z)]
        if sum(z)%2:y[-1]+=1
        assert max(map(abs,y))<=1 and int(sum(x)-sum(y))%2==0
        return tuple(y)
    X=[reduce(v((i,a),(j,b),(Q(k,2),r),(t,g)))
           for i,j,k,t in product(range(2),range(2),range(4),range(3))]
    C=[reduce(v((i,a),(j,b),(k,r))) for i,j,k in product(range(2),repeat=3)]
    def zz(x):return tuple(z%1 for z in x)
    assert len(set(map(zz,X)))==len(X)==48
    assert set(C)=={x for x in X if not any(zz(scale24(2,x))) and sum(x)%1==0}
    r=reduce(r)
    assert r in C and len(C)==8
    assert {x for x in C if all(sum(2*xi*yi for xi,yi in zip(x,y))%1==0 for y in C)}=={C[0],r}
    k0=e(3)
    assert sum(y*(y+k) for y,k in zip(r,k0))%1==0
    return X,C,r,k0

def scale24(t,x):return tuple(t*a for a in x)

freq=Q(7,4)
q=(Q(7,8),Q(1),Q(9,8))*8

def inv(l):
    t=2-freq*l
    return l/(l*l+t*t),-t/(l*l+t*t)
T=range(-20,21)

@cache
def original(x,l,j):
    return pair_sum(exp_pi(-l*(x+m)**2,freq*l*(x+m)**2+j*m) for m in T)

@cache
def first(x,l,j,c,mode):
    # k=m+j/2, c fixed lift for the phase average, both taken componentwise.
    u,v=inv(l)
    def term(m):
        k=m+Q(j,2)
        t=(k+2*x if mode==2 else k-2*x)**2
        a=(0 if mode==3 else x*k+(x*x if mode==1 else -x*x))+c*k+c*c
        return exp_pi(-u*t,2*a-(0 if mode==3 else v*t))
    return pair_sum(term(m) for m in T)

@cache
def second(x,l,j,r,k0):
    # u=m+r (r a representative of Gamma/D). Project sum m even.
    def term(m):
        u=m+r
        return exp_pi(-u*u/inv(l)[0],2*(k0-2*x)*u+j*m)
    return pair_sum(term(m) for m in T)

def analytic():
    # Explicit error bounds for the functions above.
    assert 11*3**10<2**20
    assert min(min(l,inv(l)[0],1/inv(l)[0]) for l in q)>=Q(1,2)
    assert Q(3,2)*Q(37,2)**2>=512
    assert 41*Q(1,2**620)+4*Q(1,2**512)<Q(1,2**509)
    assert 1024*24*42**23*Q(1,2**509)<Q(1,2**370)
    X,C,r,k=inputs()
    assert len(X)*2*len(C)<=1024
    w=(1,0)
    for l in q[:12]:
        w=mul(w,(l,2-freq*l))
    assert w[0]<-1 and w[1]>0 and norm(w)<2
    m=1/prod(inv(l)[0] for l in q[:12])
    assert 0<m<4 and m==(w[0]**2+w[1]**2)/prod(q[:12])
    print('Normalized continuous square root',*w)
    def direct(x,j):
        return product24(lambda i:original(x[i],q[i],j))
    def dual(x,j,c,mode):
        return product24(lambda i:first(x[i],q[i],j,c[i],mode))
    def again(x,j,u,b):
        return product24(lambda i:second(x[i],q[i],j,u[i],b*k[i]))
    A=pair_sum(direct(x,j) for x in X for j in (0,1)) # 2 Theta
    def S1(cc,mode=0):
        return pair_sum(dual(x,j,c,mode) for x in X for j in (0,1) for c in cc)
    def S2(b):
        return pair_sum(again(x,j,u,b) for x in X for j in (0,1) for u in (C[0],r))
    B=S1(C[:1])
    wrong_phase=S1(C[:1],1)
    wrong_shift=S1(C[:1],2)
    B8=S1(C)
    R2=S1((C[0],r),3) # twice the real sum with restricted k
    U,V=S2(1),S2(0)
    def same(a,b):
        assert norm(minus(a,b))*2**365<D
    def distinct(a,b):
        assert norm(minus(a,b))>D
    same(mul(w,A),B)
    same(scale(8,B),B8)
    same(R2,scale(m,U))
    distinct(scale(-1,B),mul(w,A))
    distinct(wrong_phase,mul(w,A))
    distinct(wrong_shift,mul(w,A))
    distinct(U,V)
    assert min(R2[0],U[0],V[0])>D and max(abs(z[1]) for z in (R2,U,V))*2**365<D
    # The first absolute value is taken AFTER averaging, with factor 1/2.
    # R2=2R and V=2n theta_K. Compare the unnormalized terms.
    assert (R2[0]-D//1024)**2>16*((abs(B[0])+D//1024)**2+(abs(B[1])+D//1024)**2)
    assert m*(V[0]-D//1024)>R2[0]+D//1024
    lhs=(abs(A[0])+D//1024)**2+(abs(A[1])+D//1024)**2
    upper=(w[0]**2+w[1]**2)*((V[0]-D//1024)/(4*prod(q[:12])))**2
    assert upper>lhs+D*D
    print('2 Theta in 10^-6 units (real, imaginary)',*(x*10**6//D for x in A))
    print('Raw transform, averaged transform, real transform agree to 2^-360')
    print('Wrong square root, wrong phase and wrong frequency shift detected')

if __name__=='__main__':
    codes()
    analytic()
    print('Gaussian diagnostics passed')
