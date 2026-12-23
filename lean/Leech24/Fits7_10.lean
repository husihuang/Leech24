import Leech24.FitCollection

/-!
# Fitted products for comparison row 8 at index 10
-/
namespace Leech24.Cert.Fits7_10
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (147/200)
def H : ℚ := (281/500)

def u0 : Tone := ⟨(23/10),(269/50),(735613/200000),(13983/20000)⟩
def p0 : Param := ⟨(46/25),(-35399/1000000),(141891/5000000),(5637921/5000000),⟨183/100,1580/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/1600),(33/800),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 10 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(109/50),(307/50),(31859/25000),(44349/250000)⟩
def p1 : Param := ⟨(57/25),(296373/10000000),(100199/400000),(6863869/5000000),⟨211/100,620/10000⟩⟩
def cuts1 : List ℚ := [(-141/400),(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check1 : Verified 10 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(117/50),(287/50),(1255911/500000),(35227/500000)⟩
def p2 : Param := ⟨2,(-67/31250),(1491057/10000000),(12149431/10000000),⟨183/100,1580/10000⟩⟩
def cuts2 : List ℚ := [(-141/400),(-219/800),(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check2 : Verified 10 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(3/2),(259/50),(4230857/1000000),(5019/200000)⟩
def p3 : Param := ⟨(49/25),(-57201/625000),0,(9815319/5000000),⟨183/100,1580/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check3 : Verified 10 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(37/20),(679/100),(123549/25000),(10381/1000000)⟩
def p4 : Param := ⟨(56/25),(157231/5000000),(506167/10000000),(2395311/1000000),⟨211/100,620/10000⟩⟩
def cuts4 : List ℚ := [(-39/200),(-93/800),(-309/3200),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check4 : Verified 10 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(189/100),(671/100),(5350671/1000000),(2529/250000)⟩
def p5 : Param := ⟨(57/25),(350841/10000000),(932313/10000000),(22121333/10000000),⟨211/100,620/10000⟩⟩
def cuts5 : List ℚ := [(-39/200),(-93/800),(-309/3200),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check5 : Verified 10 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(261/50),(3913349/1000000),(2203/500000)⟩
def p6 : Param := ⟨2,(-862913/10000000),0,(9707447/5000000),⟨183/100,1580/10000⟩⟩
def cuts6 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check6 : Verified 10 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def u7 : Tone := ⟨(83/50),(179/25),(3141241/1000000),(1501/500000)⟩
def p7 : Param := ⟨(54/25),(38987/2000000),(40229/10000000),(7920043/2500000),⟨211/100,620/10000⟩⟩
def cuts7 : List ℚ := [(-39/200),(-93/800),(-309/3200),(-123/1600),(-3/80),(3/25),(51/320),(159/800),(111/400),(87/200),(3/4)]

theorem check7 : Verified 10 T H u7 p7 :=
  verified (w := 3328) (cuts := cuts7) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6),(u7,p7)]

theorem checked : Group 10 T H pairs 18058 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,check7,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits7_10
