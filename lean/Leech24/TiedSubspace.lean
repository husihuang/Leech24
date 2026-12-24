import Leech24.TiedAxes

/-!
# The invariant subspace preserves a root and precisely the requested coordinate directions
-/
namespace Leech24.Ties
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Packing Real
open scoped InnerProductSpace
variable {x y : Space} {i j : Ax} {r : ℕ} {η : ℝ} {K : Submodule ℝ Space}
  {P : Space ≃L[ℝ] Space}

def left (r : ℕ) : Ax := if r = 1 then 1 else 0
def right (r : ℕ) : Ax := if r = 1 then 2 else 1

theorem diff (r : ℕ) : left r ≠ right r := by
  by_cases hr : r = 1 <;> simp [left,right,hr]

def fixedRoot (r : ℕ) := root (left r) (right r)

def head (r : ℕ) := Submodule.span ℝ {x | ∃ i : Ax, i.val < r ∧ basisVec i = x}

/-- For r ≥ 2 the extra root is already in the span of the first r axes. -/
def U (r : ℕ) := head r ⊔ ℝ ∙ fixedRoot r

theorem fixed_mem (r : ℕ) : fixedRoot r ∈ U r :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem U_zero : U 0 = ℝ ∙ fixedRoot 0 := by simp [U,head]

theorem fixed_q (r : ℕ) : q (fixedRoot r) = 4 := root_q (diff r)

theorem fixed_lattice (r : ℕ) : fixedRoot r ∈ Λ := root_mem _ _

theorem head_vanish (h : x ∈ head r) (hi : r ≤ i.val) : x i = 0 := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,hj,rfl⟩ := hy
    rw [basis_at,if_neg (show i ≠ j from fun he => by rw [he] at hi;omega)]
  | zero => rfl
  | add u w _ _ hu hw => simp [hu,hw]
  | smul a u _ hu => simp [hu]

theorem fixed_coords (r : ℕ) (i : Ax) : fixedRoot r i =
    √2 * (if i = left r then 1 else 0) - √2 * (if i = right r then 1 else 0) := by
  simp [fixedRoot,root,axisHole,basis_at]

theorem axis_iff : basisVec i ∈ U r ↔ i.val < r := by
  constructor
  · intro h
    by_contra! hi
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hh (j : Ax) (hj : r ≤ j.val) :
        a*fixedRoot r j = if j = i then 1 else 0 := by
      have ht := congrArg (fun v : Space => v j) he
      simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,head_vanish hx hj,
        zero_add,basis_at] using ht
    have hne (j : Ax) (hj : r ≤ j.val) (hn : j ≠ i) : fixedRoot r j = 0 := by
      have ha : a ≠ 0 := by
        intro hz
        have := hh i hi
        rw [hz,zero_mul,if_pos rfl] at this
        norm_num at this
      exact (mul_eq_zero.mp ((hh j hj).trans (if_neg hn))).resolve_left ha
    have hi' : fixedRoot r i ≠ 0 := by
      intro h₀
      have := hh i hi
      rw [h₀,mul_zero,if_pos rfl] at this
      norm_num at this
    have hit : i = left r ∨ i = right r := by
      by_contra! hn
      apply hi'
      simp [fixed_coords,hn.1,hn.2]
    have h₀ : r ≤ (left r).val ∧ r ≤ (right r).val := by
      by_cases h₁ : r = 1
      · subst r;decide
      simp only [left,right,if_neg h₁] at hit ⊢
      rcases hit with h|h <;> rw [h] at hi <;> norm_num at hi ⊢ <;> omega
    rcases hit with h|h
    · subst i
      have := hne (right r) h₀.2 (diff r).symm
      rw [fixed_coords,if_neg (diff r).symm,if_pos rfl] at this
      have : (√2:ℝ) = 0 := by linarith
      exact (by positivity : (√2:ℝ) ≠ 0) this
    subst i
    have := hne (left r) h₀.1 (diff r)
    rw [fixed_coords,if_pos rfl,if_neg (diff r)] at this
    have : (√2:ℝ) = 0 := by linarith
    exact (by positivity : (√2:ℝ) ≠ 0) this
  exact fun hi => Submodule.mem_sup_left (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem preserved : v i ∈ U r ↔ i.val < r := by
  rw [v,← two_smul ℝ,axisHole,smul_smul,Submodule.smul_mem_iff _ (by positivity),axis_iff]

end
end Leech24.Ties
