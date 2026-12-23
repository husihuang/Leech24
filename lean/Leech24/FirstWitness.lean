import Leech24.OuterLevel
import Leech24.NearestLists

/-!
# Exhibiting a first-shell point for each of the three holes
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

variable {d e : Space}

open Matrix
open scoped Matrix

omit [NeZero r] in
theorem level_one_of_site (W : Witness r n) (z : ZVec) (hh : CheckSite z)
    (he : dot (offset n W.centerNum z) (offset n W.centerNum z) = 16 * (n:ℤ) * (n+1)) :
    Level W.hole (relative n W.centerNum z) 1 := by
  have hq : q (relative n W.centerNum z) = sqRadius n 1 := by
    rw [q,← real_inner_self_eq_norm_sq,relative_inner,he,sqRadius]
    push_cast
    have hn := (len_pos n).ne'
    field_simp
    ring
  refine ⟨⟨?_,?_⟩,hq⟩
  · change ctr n W.centerNum + (siteNum z - ctr n W.centerNum) ∈ Standard.Λ
    rw [add_sub_cancel]
    exact site_mem z hh
  intro a i hj
  rw [hj,W.hole.radius,sqRadius,Nat.cast_one,mul_one] at hq
  have he' : (0:ℝ) < 2 / n := div_pos zero_lt_two (len_pos n)
  linarith

set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

def firstNum7 : ZVec := ![7,-1,1,1,-1,-1,-3,-3,-1,-1,1,-1,-1,1,-1,-1,3,1,-1,-1,1,-1,-1,-1]
def first7 : Space := relative 7 Data7.centerNum firstNum7

theorem level7 : Level hole7.hole first7 1 :=
  level_one_of_site hole7 firstNum7 (by decide +kernel) (by decide +kernel)

def firstNum9 : ZVec := ![4,0,2,2,-2,-2,-2,0,-2,-2,0,2,-2,-2,2,2,-2,2,-2,0,2,0,0,0]
def first9 : Space := relative 9 Data9.centerNum firstNum9

theorem level9 : Level hole9.hole first9 1 :=
  level_one_of_site hole9 firstNum9 (by decide +kernel) (by decide +kernel)

def firstNum25 : ZVec := ![2,2,2,0,2,-2,-2,0,-2,-2,-2,0,0,0,2,2,2,2,0,0,0,-2,-2,-2]
def first25 : Space := relative 25 Data25.centerNum firstNum25

theorem level25 : Level hole25.hole first25 1 :=
  level_one_of_site hole25 firstNum25 (by decide +kernel) (by decide +kernel)

end
end Leech24.ExteriorBounds
