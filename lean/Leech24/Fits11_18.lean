import Leech24.FitCollection

/-!
# Fitted products for comparison row 12 at index 18
-/
namespace Leech24.Cert.Fits11_18
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (63/125)
def H : ℚ := (33/125)

def u0 : Tone := ⟨(27/10),(121/25),(5331641/1000000),(545537/1000000)⟩
def p0 : Param := ⟨(71/50),(-626271/10000000),(37699/2500000),(3796751/5000000),⟨142/100,4362/10000⟩⟩
def cuts0 : List ℚ := [(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check0 : Verified 18 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(139/50),(507/100),(1145123/250000),(131091/500000)⟩
def p1 : Param := ⟨(73/50),(-210057/5000000),(171317/10000000),(8310397/10000000),⟨146/100,4081/10000⟩⟩
def cuts1 : List ℚ := [(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check1 : Verified 18 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(167/100),(447/100),(88477/100000),(106171/1000000)⟩
def p2 : Param := ⟨(133/100),(-356161/2000000),0,(22391923/10000000),⟨133/100,5327/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check2 : Verified 18 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(57/25),(148/25),(293897/125000),(15047/250000)⟩
def p3 : Param := ⟨(87/50),(6781/5000000),0,(8822847/10000000),⟨154/100,3688/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-3/80),(3/25),(111/400),(57/160),(87/200),(3/4)]

theorem check3 : Verified 18 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(121/25),(4543767/1000000),(5373/500000)⟩
def p4 : Param := ⟨(3/2),(-93667/625000),(276597/2000000),(9717237/5000000),⟨146/100,4081/10000⟩⟩
def cuts4 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check4 : Verified 18 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(122/25),(2295143/500000),(7377/1000000)⟩
def p5 : Param := ⟨(3/2),(-1450429/10000000),(207141/1250000),(18618909/10000000),⟨146/100,4081/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-219/800),(-15/64),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check5 : Verified 18 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(132/25),(53567/40000),(6717/1000000)⟩
def p6 : Param := ⟨(17/10),(-840603/10000000),(685077/5000000),(12312123/10000000),⟨154/100,3688/10000⟩⟩
def cuts6 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check6 : Verified 18 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def u7 : Tone := ⟨(3/2),(109/20),(35857/1000000),(541/500000)⟩
def p7 : Param := ⟨(89/50),(-149651/2500000),(679841/10000000),(4724039/5000000),⟨154/100,3688/10000⟩⟩
def cuts7 : List ℚ := [(-69/160),(-141/400),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check7 : Verified 18 T H u7 p7 :=
  verified (w := 3328) (cuts := cuts7) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6),(u7,p7)]

theorem checked : Group 18 T H pairs 14184 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,check7,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits11_18
