import Leech24.FitCollection

/-!
# Fitted products for comparison row 4 at index 10
-/
namespace Leech24.Cert.Fits3_10
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (297/500)
def H : ℚ := (46/125)

def u0 : Tone := ⟨(23/10),(267/50),(115999/31250),(478903/1000000)⟩
def p0 : Param := ⟨(183/100),(-193329/5000000),(36079/2000000),(6016371/5000000),⟨183/100,1580/10000⟩⟩
def cuts0 : List ℚ := [(-39/200),(-3/80),(3/1600),(33/800),(3/25),(87/200),(3/4)]

theorem check0 : Verified 10 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(111/50),(152/25),(1471853/1000000),(11071/50000)⟩
def p1 : Param := ⟨(56/25),(118223/5000000),(1158567/5000000),(15143/10000),⟨211/100,620/10000⟩⟩
def cuts1 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check1 : Verified 10 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(117/50),(289/50),(29377/12500),(179213/1000000)⟩
def p2 : Param := ⟨(51/25),(10069/5000000),(217867/1250000),(329997/250000),⟨183/100,1580/10000⟩⟩
def cuts2 : List ℚ := [(-141/400),(-219/800),(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check2 : Verified 10 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(101/50),(33/5),(2941267/500000),(9849/125000)⟩
def p3 : Param := ⟨(56/25),(271573/10000000),(333761/5000000),(13068363/5000000),⟨211/100,620/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(51/320),(159/800),(111/400),(87/200),(3/4)]

theorem check3 : Verified 10 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(37/20),(179/25),(419133/125000),(10619/500000)⟩
def p4 : Param := ⟨(211/100),(79791/5000000),(162463/5000000),(37718647/10000000),⟨211/100,620/10000⟩⟩
def cuts4 : List ℚ := [(-39/200),(-93/800),(-309/3200),(-123/1600),(-3/80),(3/25),(51/320),(159/800),(111/400),(87/200),(3/4)]

theorem check4 : Verified 10 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(251/50),(1005893/200000),(17543/1000000)⟩
def p5 : Param := ⟨(183/100),(-144367/1250000),0,(24109557/10000000),⟨183/100,1580/10000⟩⟩
def cuts5 : List ℚ := [(-39/200),(-249/1600),(-93/800),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check5 : Verified 10 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(267/50),(2538569/1000000),(2891/1000000)⟩
def p6 : Param := ⟨(11/5),(-726399/10000000),0,(6052267/2500000),⟨211/100,620/10000⟩⟩
def cuts6 : List ℚ := [(-39/200),(-249/1600),(-93/800),(-3/80),(33/800),(3/25),(3/4)]

theorem check6 : Verified 10 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6)]

theorem checked : Group 10 T H pairs 16796 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits3_10
