import Leech24.FitCollection

/-!
# Fitted products for comparison row 13 at index 18
-/
namespace Leech24.Cert.Fits12_18
open Radial QuadraticFit
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 30000

def T : ℚ := (289/500)
def H : ℚ := (347/1000)

def u0 : Tone := ⟨(68/25),(122/25),(2614357/500000),(84243/125000)⟩
def p0 : Param := ⟨(71/50),(-116951/2000000),(59769/2500000),(67733/100000),⟨142/100,4362/10000⟩⟩
def cuts0 : List ℚ := [(-141/400),(-39/200),(-3/80),(33/800),(3/25),(111/400),(87/200),(3/4)]

theorem check0 : Verified 18 T H u0 p0 :=
  verified (w := 3328) (cuts := cuts0) (by decide +kernel) (by decide +kernel)

def u1 : Tone := ⟨(69/25),(123/25),(2532047/500000),(185887/1000000)⟩
def p1 : Param := ⟨(71/50),(-5331/100000),(14947/400000),(1632173/2500000),⟨142/100,4362/10000⟩⟩
def cuts1 : List ℚ := [(-141/400),(-39/200),(-3/80),(3/25),(111/400),(87/200),(3/4)]

theorem check1 : Verified 18 T H u1 p1 :=
  verified (w := 3328) (cuts := cuts1) (by decide +kernel) (by decide +kernel)

def u2 : Tone := ⟨(57/25),(146/25),(1337293/500000),(18009/250000)⟩
def p2 : Param := ⟨(17/10),(-4403/1250000),0,(7915269/10000000),⟨154/100,3688/10000⟩⟩
def cuts2 : List ℚ := [(-39/200),(-93/800),(-3/80),(3/25),(111/400),(57/160),(87/200),(3/4)]

theorem check2 : Verified 18 T H u2 p2 :=
  verified (w := 3328) (cuts := cuts2) (by decide +kernel) (by decide +kernel)

def u3 : Tone := ⟨(3/2),(451/100),(202389/250000),(709/25000)⟩
def p3 : Param := ⟨(133/100),(-381737/2000000),0,(1203233/625000),⟨133/100,5327/10000⟩⟩
def cuts3 : List ℚ := [(-39/200),(-249/1600),(-93/800),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check3 : Verified 18 T H u3 p3 :=
  verified (w := 3328) (cuts := cuts3) (by decide +kernel) (by decide +kernel)

def u4 : Tone := ⟨(3/2),(473/100),(5581139/1000000),(12163/500000)⟩
def p4 : Param := ⟨(71/50),(-101569/625000),(2333/25000),(17178547/10000000),⟨142/100,4362/10000⟩⟩
def cuts4 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check4 : Verified 18 T H u4 p4 :=
  verified (w := 3328) (cuts := cuts4) (by decide +kernel) (by decide +kernel)

def u5 : Tone := ⟨(3/2),(507/100),(656389/200000),(2933/200000)⟩
def p5 : Param := ⟨(79/50),(-561333/5000000),(1302387/10000000),(6646311/5000000),⟨154/100,3688/10000⟩⟩
def cuts5 : List ℚ := [(-141/400),(-219/800),(-39/200),(-3/80),(33/800),(129/1600),(3/25),(3/4)]

theorem check5 : Verified 18 T H u5 p5 :=
  verified (w := 3328) (cuts := cuts5) (by decide +kernel) (by decide +kernel)

def u6 : Tone := ⟨(3/2),(129/20),(492541/1000000),(391/500000)⟩
def p6 : Param := ⟨(91/50),(9051/400000),0,(904181/1250000),⟨154/100,3688/10000⟩⟩
def cuts6 : List ℚ := [(-39/200),(-93/800),(-123/1600),(-183/3200),(-3/80),(3/25),(87/200),(411/800),(237/400),(3/4)]

theorem check6 : Verified 18 T H u6 p6 :=
  verified (w := 3328) (cuts := cuts6) (by decide +kernel) (by decide +kernel)

def pairs : List (Tone × Param) :=
  [(u0,p0),(u1,p1),(u2,p2),(u3,p3),(u4,p4),(u5,p5),(u6,p6)]

theorem checked : Group 18 T H pairs 15202 :=
  ⟨⟨check0,check1,check2,check3,check4,check5,check6,trivial⟩,by decide +kernel⟩

end
end Leech24.Cert.Fits12_18
