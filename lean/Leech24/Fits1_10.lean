import Leech24.FitCollection

/-!
# Fitted products for comparison row 2 at index 10
-/
namespace Leech24.Cert.Fits1_10
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (63/125)
def H : ℚ := (53/200)

def u0 : Tone := ⟨(117/50),(283/50),(2492741/1000000),(3987/6250)⟩
def p0 : Param := ⟨2,(-42471/5000000),(152969/1000000),(7362753/5000000),⟨183/100,1580/10000⟩⟩
def cuts0 : List ℚ := [(-39/200),(-3/80),(3/25),(3/4)]

theorem check0 : Verified 10 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨2,(311/50),(20847/20000),(79577/500000)⟩
def p1 : Param := ⟨(59/25),(73567/5000000),(13661/156250),(23719383/10000000),⟨211/100,620/10000⟩⟩
def cuts1 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-183/3200),(-3/80),(3/25),(51/320),(159/800),(111/400),(87/200),(3/4)]

theorem check1 : Verified 10 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(213/100),(168/25),(5256969/1000000),(114041/1000000)⟩
def p2 : Param := ⟨(54/25),(249193/10000000),(137113/2000000),(8462751/2500000),⟨211/100,620/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check2 : Verified 10 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(101/50),(177/25),(477513/125000),(33203/1000000)⟩
def p3 : Param := ⟨(211/100),(11991/625000),(430553/5000000),(10474293/2500000),⟨211/100,620/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-309/3200),(-123/1600),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check3 : Verified 10 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(271/50),(376389/200000),(23449/1000000)⟩
def p4 : Param := ⟨(58/25),(-126667/2000000),0,(26001753/10000000),⟨211/100,620/10000⟩⟩
def cuts4 : List ℚ := [(-39/200),(-249/1600),(-93/800),(-3/80),(33/800),(3/25),(3/4)]

theorem check4 : Verified 10 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(47/25),(63/10),(542829/500000),(717/40000)⟩
def p5 : Param := ⟨(61/25),(141651/10000000),(387809/10000000),(13150337/5000000),⟨211/100,620/10000⟩⟩
def cuts5 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-183/3200),(-3/80),(3/25),(51/320),(159/800),(111/400),(87/200),(3/4)]

theorem check5 : Verified 10 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(79/50),(267/50),(3168013/1000000),(14309/1000000)⟩
def p6 : Param := ⟨(11/5),(-687851/10000000),0,(13287607/5000000),⟨211/100,620/10000⟩⟩
def cuts6 : List ℚ := [(-39/200),(-93/800),(-3/80),(33/800),(3/25),(3/4)]

theorem check6 : Verified 10 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6)]

theorem checked : Group 10 T H pairs 16302 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits1_10
