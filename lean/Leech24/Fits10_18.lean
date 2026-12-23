import Leech24.FitCollection

/-!
# Fitted products for comparison row 11 at index 18
-/
namespace Leech24.Cert.Fits10_18
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (83/200)
def H : ℚ := (179/1000)

def u0 : Tone := ⟨(72/25),(26/5),(506209/125000),(393311/1000000)⟩
def p0 : Param := ⟨(73/50),(-61007/2000000),0,(5218067/5000000),⟨146/100,4081/10000⟩⟩
def cuts0 : List ℚ := [(-39/200),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check0 : Verified 18 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(27/10),(121/25),(5287383/1000000),(196291/500000)⟩
def p1 : Param := ⟨(71/50),(-626271/10000000),(37699/2500000),(3796751/5000000),⟨142/100,4362/10000⟩⟩
def cuts1 : List ℚ := [(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check1 : Verified 18 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(7/4),(451/100),(202389/250000),(20387/125000)⟩
def p2 : Param := ⟨(133/100),(-41453/250000),(559497/10000000),(20123843/10000000),⟨133/100,5327/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-249/1600),(-93/800),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check2 : Verified 18 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(11/5),(61/10),(329169/200000),(33321/1000000)⟩
def p3 : Param := ⟨(93/50),(19841/2000000),0,(11165569/10000000),⟨154/100,3688/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(111/400),(57/160),(87/200),(3/4)]

theorem check3 : Verified 18 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(123/25),(4604197/1000000),(3257/500000)⟩
def p4 : Param := ⟨(77/50),(-1421353/10000000),(2093201/10000000),(1353917/625000),⟨154/100,3688/10000⟩⟩
def cuts4 : List ℚ := [(-141/400),(-219/800),(-15/64),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check4 : Verified 18 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(107/20),(1163663/1000000),(5131/1000000)⟩
def p5 : Param := ⟨(89/50),(-768421/10000000),(861167/5000000),(3508319/2500000),⟨154/100,3688/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check5 : Verified 18 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(124/25),(132439/31250),(3529/1000000)⟩
def p6 : Param := ⟨(79/50),(-676813/5000000),(100099/500000),(5349891/2500000),⟨154/100,3688/10000⟩⟩
def cuts6 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check6 : Verified 18 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def u7 : Tone := ⟨(79/50),(567/100),(1239731/250000),(629/250000)⟩
def p7 : Param := ⟨(19/10),(-66189/2000000),0,(1501649/2000000),⟨154/100,3688/10000⟩⟩
def cuts7 : List ℚ := [(-69/160),(-141/400),(-39/200),(-3/80),(3/1600),(33/800),(3/25),(3/4)]

theorem check7 : Verified 18 T H u7 p7 :=
  verified (w := 3328) (cuts := cuts7) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6),(u7,p7)]

theorem checked : Group 18 T H pairs 15634 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,check7,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits10_18
