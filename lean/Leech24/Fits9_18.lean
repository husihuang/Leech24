import Leech24.FitCollection

/-!
# Fitted products for comparison row 10 at index 18
-/
namespace Leech24.Cert.Fits9_18
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (163/500)
def H : ℚ := (119/1000)

def u0 : Tone := ⟨(287/100),(109/20),(163533/50000),(72599/125000)⟩
def p0 : Param := ⟨(77/50),(-39173/2500000),0,(212737/156250),⟨154/100,3688/10000⟩⟩
def cuts0 : List ℚ := [(-39/200),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check0 : Verified 18 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(99/50),(451/100),(202389/250000),(190349/1000000)⟩
def p1 : Param := ⟨(133/100),(-142027/1000000),(9377/156250),(17976187/10000000),⟨133/100,5327/10000⟩⟩
def cuts1 : List ℚ := [(-39/200),(-93/800),(-3/80),(33/800),(3/25),(3/4)]

theorem check1 : Verified 18 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(72/25),(129/25),(2065761/500000),(31899/250000)⟩
def p2 : Param := ⟨(73/50),(-166317/5000000),0,(1151641/1000000),⟨146/100,4081/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check2 : Verified 18 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(241/100),(347/50),(58074/15625),(49491/1000000)⟩
def p3 : Param := ⟨(93/50),(6403/500000),0,(22512183/5000000),⟨154/100,3688/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-183/3200),(-3/80),(3/25),(3/4)]

theorem check3 : Verified 18 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(99/50),(611/100),(1972823/1000000),(39659/1000000)⟩
def p4 : Param := ⟨(99/50),(72247/10000000),0,(443657/400000),⟨154/100,3688/10000⟩⟩
def cuts4 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(111/400),(57/160),(87/200),(3/4)]

theorem check4 : Verified 18 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(507/100),(738377/200000),(4799/1000000)⟩
def p5 : Param := ⟨(83/50),(-1207611/10000000),(2504753/10000000),(22743123/10000000),⟨154/100,3688/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-219/800),(-15/64),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check5 : Verified 18 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(137/25),(21769/40000),(4711/1000000)⟩
def p6 : Param := ⟨(19/10),(-11981/200000),(750487/5000000),(541993/400000),⟨154/100,3688/10000⟩⟩
def cuts6 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/1600),(33/800),(3/25),(3/4)]

theorem check6 : Verified 18 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def u7 : Tone := ⟨(3/2),(136/25),(861317/1000000),(349/250000)⟩
def p7 : Param := ⟨(93/50),(-655719/10000000),(882273/5000000),(7125131/5000000),⟨154/100,3688/10000⟩⟩
def cuts7 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(3/1600),(33/800),(3/25),(3/4)]

theorem check7 : Verified 18 T H u7 p7 :=
  verified (w := 3328) (cuts := cuts7) (by decide +kernel) (by decide +kernel)

def u8 : Tone := ⟨(3/2),(503/100),(4012593/1000000),(241/200000)⟩
def p8 : Param := ⟨(81/50),(-1273723/10000000),(1303507/5000000),(23171519/10000000),⟨154/100,3688/10000⟩⟩
def cuts8 : List ℚ := [(-141/400),(-219/800),(-15/64),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check8 : Verified 18 T H u8 p8 :=
  verified (w := 3328) (cuts := cuts8) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6),(u7,p7),(u8,p8)]

theorem checked : Group 18 T H pairs 25680 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,check7,check8,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits9_18
