import Leech24.FitCollection

/-!
# Fitted products for comparison row 5 at index 16
-/
namespace Leech24.Cert.Fits4_16
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (297/500)
def H : ℚ := (46/125)

def u0 : Tone := ⟨(263/100),(261/50),(2035069/500000),(422173/500000)⟩
def p0 : Param := ⟨(8/5),(-173769/5000000),(132757/2000000),(4147177/5000000),⟨160/100,2540/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 16 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(5/2),(149/25),(1828007/1000000),(57783/1000000)⟩
def p1 : Param := ⟨(44/25),(1547/250000),0,(1292329/1000000),⟨160/100,2540/10000⟩⟩
def cuts1 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check1 : Verified 16 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(111/50),(629/100),(189677/250000),(10609/200000)⟩
def p2 : Param := ⟨(47/25),(191807/10000000),0,(1636921/1250000),⟨160/100,2540/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(111/400),(57/160),(87/200),(3/4)]

theorem check2 : Verified 16 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(3/2),(251/50),(1127613/250000),(17613/1000000)⟩
def p3 : Param := ⟨(43/25),(-225199/2000000),(222827/10000000),(15812643/10000000),⟨160/100,2540/10000⟩⟩
def cuts3 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check3 : Verified 16 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(243/50),(5708233/1000000),(10993/1000000)⟩
def p4 : Param := ⟨(8/5),(-1364251/10000000),(191339/10000000),(17467347/10000000),⟨160/100,2540/10000⟩⟩
def cuts4 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check4 : Verified 16 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(136/25),(266743/250000),(1099/100000)⟩
def p5 : Param := ⟨(49/25),(-578873/10000000),0,(10735783/10000000),⟨160/100,2540/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check5 : Verified 16 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(287/50),(611811/125000),(523/100000)⟩
def p6 : Param := ⟨(51/25),(-72667/2500000),0,(8607003/10000000),⟨160/100,2540/10000⟩⟩
def cuts6 : List ℚ := [(-69/160),(-141/400),(-39/200),(-3/80),(3/1600),(33/800),(3/25),(3/4)]

theorem check6 : Verified 16 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6)]

theorem checked : Group 16 T H pairs 17866 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits4_16
