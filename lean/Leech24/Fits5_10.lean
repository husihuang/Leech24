import Leech24.FitCollection

/-!
# Fitted products for comparison row 6 at index 10
-/
namespace Leech24.Cert.Fits5_10
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (131/200)
def H : ℚ := (223/500)

def u0 : Tone := ⟨(117/50),(271/50),(3452741/1000000),(171243/250000)⟩
def p0 : Param := ⟨(46/25),(-305207/10000000),(64147/1250000),(11218219/10000000),⟨183/100,1580/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 10 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(117/50),(287/50),(517237/200000),(41361/500000)⟩
def p1 : Param := ⟨2,(-67/31250),(1491057/10000000),(12149431/10000000),⟨183/100,1580/10000⟩⟩
def cuts1 : List ℚ := [(-141/400),(-219/800),(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check1 : Verified 10 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(52/25),(311/50),(225909/200000),(19621/250000)⟩
def p2 : Param := ⟨(58/25),(133471/5000000),(1980937/10000000),(8032743/5000000),⟨211/100,620/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check2 : Verified 10 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(52/25),(309/50),(161943/125000),(5743/100000)⟩
def p3 : Param := ⟨(58/25),(1918/78125),(2002573/10000000),(7783089/5000000),⟨211/100,620/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-3/80),(3/25),(159/800),(111/400),(87/200),(3/4)]

theorem check3 : Verified 10 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(249/50),(1394681/250000),(35191/1000000)⟩
def p4 : Param := ⟨(183/100),(-1130861/10000000),0,(2590117/1000000),⟨183/100,1580/10000⟩⟩
def cuts4 : List ℚ := [(-39/200),(-249/1600),(-93/800),(-3/80),(3/25),(3/4)]

theorem check4 : Verified 10 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(271/50),(376389/200000),(29281/1000000)⟩
def p5 : Param := ⟨(56/25),(-623369/10000000),0,(10152831/5000000),⟨211/100,620/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(3/25),(3/4)]

theorem check5 : Verified 10 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(37/20),7,(3934349/1000000),(15031/1000000)⟩
def p6 : Param := ⟨(54/25),(118633/5000000),(50079/2500000),(15495613/5000000),⟨211/100,620/10000⟩⟩
def cuts6 : List ℚ := [(-39/200),(-93/800),(-309/3200),(-123/1600),(-3/80),(3/25),(51/320),(159/800),(111/400),(87/200),(3/4)]

theorem check6 : Verified 10 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def u7 : Tone := ⟨(193/100),(669/100),(110123/20000),(11867/1000000)⟩
def p7 : Param := ⟨(57/25),(162817/5000000),(892097/10000000),(4835043/2000000),⟨211/100,620/10000⟩⟩
def cuts7 : List ℚ := [(-39/200),(-93/800),(-309/3200),(-123/1600),(-3/80),(3/25),(51/320),(159/800),(111/400),(87/200),(3/4)]

theorem check7 : Verified 10 T H u7 p7 :=
  verified (w := 3328) (cuts := cuts7) (by decide +kernel) (by decide +kernel)

def u8 : Tone := ⟨(3/2),(247/50),(5908507/1000000),(5023/1000000)⟩
def p8 : Param := ⟨(183/100),(-21277/200000),0,(25569559/10000000),⟨183/100,1580/10000⟩⟩
def cuts8 : List ℚ := [(-39/200),(-249/1600),(-93/800),(-3/80),(3/25),(3/4)]

theorem check8 : Verified 10 T H u8 p8 :=
  verified (w := 3328) (cuts := cuts8) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6),(u7,p7),(u8,p8)]

theorem checked : Group 10 T H pairs 15791 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,check7,check8,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits5_10
