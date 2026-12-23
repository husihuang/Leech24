import Leech24.FitCollection

/-!
# Fitted products for comparison row 15 at index 18
-/
namespace Leech24.Cert.Fits14_18
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (147/200)
def H : ℚ := (281/500)

def u0 : Tone := ⟨(27/10),(501/100),(193647/40000),(470173/500000)⟩
def p0 : Param := ⟨(73/50),(-489247/10000000),(22683/625000),(6449587/10000000),⟨146/100,4081/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 18 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(213/100),(119/20),(27591/12500),(42427/1000000)⟩
def p1 : Param := ⟨(83/50),(4277/5000000),0,(3309909/5000000),⟨154/100,3688/10000⟩⟩
def cuts1 : List ℚ := [(-39/200),(-93/800),(-3/80),(3/25),(87/200),(411/800),(237/400),(3/4)]

theorem check1 : Verified 18 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(3/2),(269/50),(399247/500000),(5117/1000000)⟩
def p2 : Param := ⟨(17/10),(-314227/5000000),0,(7230171/10000000),⟨154/100,3688/10000⟩⟩
def cuts2 : List ℚ := [(-69/160),(-141/400),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check2 : Verified 18 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(213/100),(591/100),(480673/200000),(2469/500000)⟩
def p3 : Param := ⟨(83/50),(-1127/625000),0,(654163/1000000),⟨154/100,3688/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-3/80),(3/25),(87/200),(411/800),(237/400),(3/4)]

theorem check3 : Verified 18 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(493/100),(2348847/500000),(4349/1000000)⟩
def p4 : Param := ⟨(3/2),(-638497/5000000),(163911/2000000),(12197179/10000000),⟨146/100,4081/10000⟩⟩
def cuts4 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check4 : Verified 18 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(489/100),(10169/2000),(1411/500000)⟩
def p5 : Param := ⟨(3/2),(-264797/2000000),(41403/625000),(12672643/10000000),⟨146/100,4081/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check5 : Verified 18 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5)]

theorem checked : Group 18 T H pairs 19921 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits14_18
