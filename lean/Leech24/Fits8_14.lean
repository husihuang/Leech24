import Leech24.FitCollection

/-!
# Fitted products for comparison row 9 at index 14
-/
namespace Leech24.Cert.Fits8_14
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (147/200)
def H : ℚ := (281/500)

def u0 : Tone := ⟨(263/100),(53/10),(240407/62500),(63019/125000)⟩
def p0 : Param := ⟨(41/25),(-55847/2000000),(85151/1000000),(218401/250000),⟨160/100,2750/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-93/800),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 14 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(263/100),(263/50),(397767/100000),(182171/500000)⟩
def p1 : Param := ⟨(8/5),(-78773/2500000),(68671/1000000),(7735921/10000000),⟨160/100,2750/10000⟩⟩
def cuts1 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check1 : Verified 14 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(111/50),(311/50),(923157/1000000),(18173/250000)⟩
def p2 : Param := ⟨(48/25),(7689/500000),0,(13994831/10000000),⟨160/100,2750/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check2 : Verified 14 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(259/100),(263/50),(802857/200000),(25203/500000)⟩
def p3 : Param := ⟨(41/25),(-332187/10000000),(86089/1250000),(1785193/2000000),⟨160/100,2750/10000⟩⟩
def cuts3 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check3 : Verified 14 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(271/50),(81333/50000),(3243/500000)⟩
def p4 : Param := ⟨(51/25),(-606037/10000000),0,(2581601/2000000),⟨160/100,2750/10000⟩⟩
def cuts4 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check4 : Verified 14 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(279/50),(6479/62500),(1923/1000000)⟩
def p5 : Param := ⟨(53/25),(-439841/10000000),0,(11570179/10000000),⟨160/100,2750/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check5 : Verified 14 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5)]

theorem checked : Group 14 T H pairs 22243 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits8_14
