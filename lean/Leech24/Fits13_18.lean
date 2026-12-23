import Leech24.FitCollection

/-!
# Fitted products for comparison row 14 at index 18
-/
namespace Leech24.Cert.Fits13_18
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (323/500)
def H : ℚ := (433/1000)

def u0 : Tone := ⟨(27/10),(122/25),(131391/25000),(288419/500000)⟩
def p0 : Param := ⟨(71/50),(-594243/10000000),(299/16000),(6569201/10000000),⟨142/100,4362/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 18 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(27/10),5,(4899201/1000000),(163321/500000)⟩
def p1 : Param := ⟨(73/50),(-497249/10000000),(354651/10000000),(1637607/2500000),⟨146/100,4081/10000⟩⟩
def cuts1 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check1 : Verified 18 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(11/5),(147/25),(2540433/1000000),(30927/500000)⟩
def p2 : Param := ⟨(17/10),(-12521/5000000),0,(7414169/10000000),⟨154/100,3688/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-3/80),(3/25),(87/200),(237/400),(3/4)]

theorem check2 : Verified 18 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(3/2),(459/100),(178461/250000),(1253/100000)⟩
def p3 : Param := ⟨(69/50),(-1750231/10000000),0,(16509321/10000000),⟨138/100,4722/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check3 : Verified 18 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(481/100),(1042751/200000),(12037/1000000)⟩
def p4 : Param := ⟨(73/50),(-295229/2000000),(210779/2500000),(14816461/10000000),⟨146/100,4081/10000⟩⟩
def cuts4 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check4 : Verified 18 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(53/10),(1008987/1000000),(3449/500000)⟩
def p5 : Param := ⟨(83/50),(-376793/5000000),(245593/5000000),(8631837/10000000),⟨154/100,3688/10000⟩⟩
def cuts5 : List ℚ := [(-69/160),(-141/400),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check5 : Verified 18 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(103/20),(285009/125000),(2/625)⟩
def p6 : Param := ⟨(81/50),(-194903/2000000),(436283/5000000),(11088349/10000000),⟨154/100,3688/10000⟩⟩
def cuts6 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check6 : Verified 18 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6)]

theorem checked : Group 18 T H pairs 16379 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits13_18
