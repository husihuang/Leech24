import Leech24.FitCollection

/-!
# Fitted products for comparison row 7 at index 16
-/
namespace Leech24.Cert.Fits6_16
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (131/200)
def H : ℚ := (223/500)

def u0 : Tone := ⟨(263/100),(261/50),(4138517/1000000),(772313/1000000)⟩
def p0 : Param := ⟨(8/5),(-173769/5000000),(132757/2000000),(4147177/5000000),⟨160/100,2540/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 16 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(263/100),(263/50),(501683/125000),(3661/31250)⟩
def p1 : Param := ⟨(8/5),(-78773/2500000),(68671/1000000),(7735921/10000000),⟨160/100,2540/10000⟩⟩
def cuts1 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check1 : Verified 16 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(111/50),(307/50),(133861/100000),(31731/500000)⟩
def p2 : Param := ⟨(46/25),(3893/312500),0,(2222001/2000000),⟨160/100,2540/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(111/400),(57/160),(87/200),(3/4)]

theorem check2 : Verified 16 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(57/25),(32/5),(82487/1000000),(6037/200000)⟩
def p3 : Param := ⟨(183/100),(4917/200000),0,(13288173/10000000),⟨160/100,2540/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check3 : Verified 16 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(279/50),(2898349/500000),(1761/200000)⟩
def p4 : Param := ⟨(49/25),(-27253/625000),0,(70303/78125),⟨160/100,2540/10000⟩⟩
def cuts4 : List ℚ := [(-69/160),(-141/400),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check4 : Verified 16 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(51/10),(3752307/1000000),(4041/500000)⟩
def p5 : Param := ⟨(44/25),(-492051/5000000),(11433/10000000),(13095129/10000000),⟨160/100,2540/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check5 : Verified 16 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5)]

theorem checked : Group 16 T H pairs 19415 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits6_16
