import Leech24.Coordinates
import Leech24.Cosets

/-!
# The support of the averaged Fourier sum

The allowed part of D* is handled as a subtype. If it is nonempty,
subtraction of one solution is an equivalence with Γ*. If it is empty,
the original shifted series vanishes.
-/
namespace Leech24
noncomputable section
open Coordinates
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {D : Submodule ℤ V} {G X : Type*} [AddCommGroup G] [AddCommGroup X]
variable {T : TwoLifts D G} {R : Representatives T X}

theorem TwoLifts.base_subset (T : TwoLifts D G) (he : EvenSq (D : Set V)) :
    (D : Set V) ⊆ T.gamma := by
  have h0 : T.rep 0 ∈ D := by
    obtain ⟨z, hz, h⟩ := T.add 0 0
    rw [add_zero, add_assoc] at h
    have h' : T.rep 0 + z = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [eq_neg_of_add_eq_zero_left h']
    exact D.neg_mem hz
  intro x hx
  refine ⟨0, fun c => ?_, x - T.rep 0, D.sub_mem hx h0, by abel⟩
  rw [real_inner_comm, two_mul, ← inner_add_left]
  exact he.self_dual_subset (T.dbl c) _ h0

namespace Representatives

def allowedSet (T : TwoLifts D G) : Set (Frequencies D) := {k | allowed T k.val}

def freqEquiv (he : EvenSq (D : Set V)) (k₀ : Frequencies D) (ha : k₀ ∈ allowedSet T) :
    dualSet T.gamma ≃ allowedSet T where
  toFun u := by
    have hd : Dual D u.val := fun x hx => u.property _ (T.base_subset he hx)
    refine ⟨⟨u.val + k₀.val, hd.add k₀.property⟩, ?_⟩
    apply (T.coset_iff (hd.add k₀.property) k₀.property ha).mpr
    rw [add_sub_cancel_right]
    exact u.property
  invFun k := ⟨k.val.val - k₀.val, (T.coset_iff k.val.property k₀.property ha).mp k.property⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (Subtype.ext (sub_add_cancel _ _))

@[simp] theorem freqEquiv_apply (he : EvenSq (D : Set V)) (k₀ : Frequencies D)
    (ha : k₀ ∈ allowedSet T) (u : dualSet T.gamma) :
    ((freqEquiv he k₀ ha) u).val.val = u.val + k₀.val := rfl

/-- An exact change of variables, including the zero extension on
disallowed frequencies. -/
theorem sum_allowed (he : EvenSq (D : Set V)) (k₀ : Frequencies D)
    (ha : k₀ ∈ allowedSet T) (g : V → ℝ) {r : ℝ}
    (h : HasSum (fun u : dualSet T.gamma => g (u.val + k₀.val)) r) :
    HasSum ((allowedSet T).indicator (fun k => g k.val)) r := by
  rw [← hasSum_subtype_iff_indicator, ← (freqEquiv he k₀ ha).hasSum_iff]
  exact h

variable [Fintype G]

theorem no_allowed (he : EvenSq (D : Set V)) (hn : ∀ k : Frequencies D, k ∉ allowedSet T)
    {w : V → ℂ} {s : ℂ} (h : HasSum (R.term w) s) : s = 0 := by
  have hh := R.averaged he h
  have heq : (fun u => R.term w u * (T.asPhase he u.2.property).avg) = fun _ => 0 := by
    funext u
    have ht : ¬ (T.asPhase he u.2.property).Allowed :=
      mt (T.allowed_iff he u.2.property).mp (hn u.2)
    rw [(T.asPhase he u.2.property).avg_zero ht, mul_zero]
  rw [heq] at hh
  exact hh.unique hasSum_zero

end Representatives
end
end Leech24
