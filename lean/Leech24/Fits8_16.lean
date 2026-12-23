import Leech24.FitCollection

/-!
# Fitted products for comparison row 9 at index 16
-/
namespace Leech24.Cert.Fits8_16
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (147/200)
def H : ℚ := (281/500)

def u0 : Tone := ⟨(263/100),(53/10),(240407/62500),(63019/125000)⟩
def p0 : Param := ⟨(8/5),(-56507/2000000),(35803/500000),(3673213/5000000),⟨160/100,2540/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 16 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(263/100),(263/50),(397767/100000),(182171/500000)⟩
def p1 : Param := ⟨(8/5),(-78773/2500000),(68671/1000000),(7735921/10000000),⟨160/100,2540/10000⟩⟩
def cuts1 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check1 : Verified 16 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(111/50),(311/50),(923157/1000000),(18173/250000)⟩
def p2 : Param := ⟨(9/5),(85233/5000000),0,(10489177/10000000),⟨160/100,2540/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(111/400),(57/160),(87/200),(3/4)]

theorem check2 : Verified 16 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(259/100),(263/50),(802857/200000),(25203/500000)⟩
def p3 : Param := ⟨(8/5),(-167207/5000000),(114641/2000000),(232151/312500),⟨160/100,2540/10000⟩⟩
def cuts3 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check3 : Verified 16 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(271/50),(81333/50000),(3243/500000)⟩
def p4 : Param := ⟨(47/25),(-14899/250000),0,(9546509/10000000),⟨160/100,2540/10000⟩⟩
def cuts4 : List ℚ := [(-69/160),(-141/400),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check4 : Verified 16 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(279/50),(6479/62500),(1923/1000000)⟩
def p5 : Param := ⟨(48/25),(-217627/5000000),0,(4230259/5000000),⟨160/100,2540/10000⟩⟩
def cuts5 : List ℚ := [(-69/160),(-141/400),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check5 : Verified 16 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5)]

theorem checked : Group 16 T H pairs 22243 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits8_16
