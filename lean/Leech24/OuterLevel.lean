import Leech24.GreenDual

/-!
# The level of an exterior point and its labels at level one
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

def Outer (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) :=
  H.center + x ∈ Standard.Λ ∧ ∀ a i, x ≠ H.y a i

def sqRadius (n : ℕ) (k : ℕ) : ℝ := 2 + 2*k/(n:ℝ)

def Level (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) (k : ℕ) :=
  Outer H x ∧ q x = sqRadius n k

theorem Outer.level (hx : Outer H x) : ∃ k : ℕ, 1 ≤ k ∧ Level H x k := by
  obtain ⟨k,_,hk,hq,_⟩ := H.shell standard_min standard_even hx.1 hx.2
  exact ⟨k,hk,hx,by simpa only [Fintype.card_fin,sqRadius] using hq⟩

omit [NeZero n] in
theorem unit_mass {f : Fin n → ℕ} (hf : ∑ i, f i = 1) :
    ∃ j, ∀ i, f i = if i=j then 1 else 0 := by
  have hn : ∃ j, f j ≠ 0 := by
    by_contra! h
    simp [h] at hf
  obtain ⟨j,hj⟩ := hn
  have ht := sum_erase_add _ f (mem_univ j)
  rw [hf] at ht
  have he : ∑ i ∈ univ.erase j, f i = 0 := by omega
  refine ⟨j,fun i => ?_⟩
  by_cases hi : i=j
  · rw [if_pos hi,hi]
    omega
  rw [if_neg hi]
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hi,mem_univ i⟩)).trans he.le)

theorem Level.label (h : Level H x 1) (a : Fin r) :
    ∃ j, ∀ i, ⟪x,H.y a i⟫ = 1/(n:ℝ) - if i=j then 1 else 0 := by
  obtain ⟨k,m,_,hq,hs,hm⟩ := H.shell standard_min standard_even h.1.1 h.1.2
  rw [h.2,sqRadius,Fintype.card_fin,Nat.cast_one] at hq
  have hk : k = 1 := by
    have hn := (len_pos n).ne'
    field_simp at hq
    exact_mod_cast (show (k:ℝ) = 1 by linarith only [hq])
  subst k
  obtain ⟨j,hj⟩ := unit_mass (hs a)
  refine ⟨j,fun i => ?_⟩
  rw [hm,hj,Fintype.card_fin]
  split <;> simp

end
end Leech24.ExteriorBounds
