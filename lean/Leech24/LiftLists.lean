import Leech24.LiftExamples

/-!
# Explicit and exhaustive lists of the four layers of B.9.2
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

theorem list_complete {n : ℕ} (hn : 0 < n) (hc : (lifts p b h s).ncard = n)
    (f : Fin n → ZVec)
    (hv : ∀ t, (∀ i, 2*(p:ℤ) ∣ f t i - b i) ∧ 4 ∣ tot (f t) - 2*h ∧ Frame.energy (f t) = s)
    (hd : ∀ t u, t ≠ u → ∃ i, f t i ≠ f u i) :
    lifts p b h s = Set.range f := by
  have hi : Function.Injective f := by
    intro t u he
    by_contra hu
    obtain ⟨i,hi⟩ := hd t u hu
    exact hi (congrFun he i)
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.finite_of_ncard_pos (hc.symm ▸ hn))
  · rintro a ⟨t,rfl⟩
    exact hv t
  rw [hc,← Set.image_univ,Set.ncard_image_of_injOn hi.injOn,Set.ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

def layer46 (t : Fin 22) : ZVec := fun i => if i.val = t.val+2 then 5 else b3 i

def layer58 (t : Fin 4) : ZVec := fun i =>
  if i.val = t.val%2 then (if t.val < 2 then 6 else -6) else b3 i

def layer276 (t : Fin 3) : ZVec := fun i => if i.val = t.val+10 then -8 else b7 i

def layer332 (t : Fin 8) : ZVec := fun i =>
  if t.val < 7 then (if i.val = t.val+2 then -10 else b7 i)
  else if 10 ≤ i.val ∧ i.val < 13 then -8 else b7 i

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

theorem example3 :
    lifts 3 b3 0 46 = Set.range layer46 ∧ lifts 3 b3 0 58 = Set.range layer58 := by
  exact ⟨list_complete (by decide) b3_0_46 layer46 (by decide +kernel) (by decide +kernel),
    list_complete (by decide) b3_0_58 layer58 (by decide +kernel) (by decide +kernel)⟩

theorem example7 :
    lifts 7 b7 1 276 = Set.range layer276 ∧ lifts 7 b7 1 332 = Set.range layer332 := by
  exact ⟨list_complete (by decide) b7_1_276 layer276 (by decide +kernel) (by decide +kernel),
    list_complete (by decide) b7_1_332 layer332 (by decide +kernel) (by decide +kernel)⟩

end
end Leech24.Ternary
