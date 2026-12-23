import Leech24.FitCollection

/-!
# Fitted products for comparison row 3 at index 14
-/
namespace Leech24.Cert.Fits2_14
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (63/125)
def H : ℚ := (53/200)

def u0 : Tone := ⟨(69/25),(283/50),(2492741/1000000),(599959/1000000)⟩
def p0 : Param := ⟨(42/25),(-4779/2000000),(673849/10000000),(7185227/5000000),⟨160/100,2750/10000⟩⟩
def cuts0 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check0 : Verified 14 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(263/100),(259/50),(514437/125000),(229723/1000000)⟩
def p1 : Param := ⟨(8/5),(-189747/5000000),(670797/10000000),(2353467/2500000),⟨160/100,2750/10000⟩⟩
def cuts1 : List ℚ := [(-39/200),(-3/80),(3/25),(3/4)]

theorem check1 : Verified 14 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(119/50),(166/25),(5304633/1000000),(35457/500000)⟩
def p2 : Param := ⟨(48/25),(43879/2000000),0,(7138979/2500000),⟨160/100,2750/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(51/320),(159/800),(111/400),(87/200),(3/4)]

theorem check2 : Verified 14 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(107/50),(617/100),(142619/100000),(6193/100000)⟩
def p3 : Param := ⟨(52/25),(17/1600),0,(4569553/2500000),⟨160/100,2750/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check3 : Verified 14 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(219/100),(179/25),(573949/200000),(16849/1000000)⟩
def p4 : Param := ⟨(47/25),(65789/5000000),0,(594847/156250),⟨160/100,2750/10000⟩⟩
def cuts4 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check4 : Verified 14 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(163/100),(247/50),(1000467/200000),(7647/500000)⟩
def p5 : Param := ⟨(43/25),(-143189/1250000),0,(20608543/10000000),⟨160/100,2750/10000⟩⟩
def cuts5 : List ℚ := [(-39/200),(-93/800),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check5 : Verified 14 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(279/50),(12173/500000),(807/250000)⟩
def p6 : Param := ⟨(56/25),(-110731/2500000),0,(7055217/5000000),⟨160/100,2750/10000⟩⟩
def cuts6 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check6 : Verified 14 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def u7 : Tone := ⟨(3/2),(11/2),(4151/50000),(2103/1000000)⟩
def p7 : Param := ⟨(11/5),(-32877/625000),0,(7596417/5000000),⟨160/100,2750/10000⟩⟩
def cuts7 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check7 : Verified 14 T H u7 p7 :=
  verified (w := 3328) (cuts := cuts7) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6),(u7,p7)]

theorem checked : Group 14 T H pairs 28747 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,check7,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits2_14
