import Leech24.GridTransfer

/-!
# Relaxed and exact targets for one rectangle in the parameter grid
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

variable {P : Row} {Y : Band} {a k x y z i j ε₀ ρ : ℚ}

inductive Mode where
  | base | relaxed

def Mode.eps : Mode → ℚ
  | .base => 0
  | .relaxed => 1/100

def Mode.start : Mode → ℚ
  | .base => 23
  | .relaxed => 91/4

def Mode.ratio : Mode → ℚ
  | .base => 963601/1000000
  | .relaxed => 995292/1000000

theorem Mode.small (M : Mode) : 0 < (M.ratio:ℝ) ∧ (M.ratio:ℝ) < 1 := by
  cases M <;> norm_num [ratio]

theorem Mode.eps_range (M : Mode) : 0 ≤ (M.eps:ℝ) ∧ (M.eps:ℝ) ≤ 1/20 := by
  cases M <;> norm_num [eps]

def denom (P : Row) (i r ε₀ : ℚ) :=
  min (P.L-P.m*ε₀) (2/P.n*(i-((P.n:ℚ)+1)*r)-11*ε₀)

theorem denom_le (hp : 0 < P.n) (hi : (i:ℝ) ≤ J) (hh : h ≤ (y:ℝ)) :
    (denom P i y ε₀:ℝ) ≤ marginTarget P.n J h P.L P.m ε₀ := by
  unfold denom marginTarget
  push_cast
  have hn : 0 < (P.n:ℝ) := by exact_mod_cast hp
  refine min_le_min le_rfl (sub_le_sub ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub hi (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity)

def high (r j ε₀ : ℚ) :=
  if j = 0 then 172/5 else
  min (172/5) (r-1+12*ε₀+min (54/125*j) (min (23/125*j+56/5) (247/500*j-54/25)))

theorem cap_le (hu : h ≤ (y:ℝ)) (hi : j = 0 ∨ J ≤ (j:ℝ)) :
    stretchBound J h (12*ε₀) ≤ (high y j ε₀:ℝ) := by
  unfold high stretchBound
  split
  · push_cast
    exact (min_le_left _ _).trans (by norm_num)
  rename_i hn
  have hj := hi.resolve_left hn
  push_cast
  refine min_le_min (by norm_num) (add_le_add (by linarith only [hu]) ?_)
  exact min_le_min (by linarith only [hj]) (min_le_min (by linarith only [hj])
    (by linarith only [hj]))

end
end Leech24.SpectrumGrid
