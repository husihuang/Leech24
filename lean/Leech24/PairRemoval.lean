import Leech24.BilinearProduct
import Leech24.PairIndex
import Leech24.ResidualAlternates

/-!
# Removing one pairing pattern without changing the octad components
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

variable {e : ↥(labels c) × Bool ≃ I}

theorem Compatible.delta_self (h : Compatible c e) : entry (delta e) c = 1 := by
  unfold Compatible at h
  simp only [entry,delta_apply,basis_kronecker,h,if_true,prod_const_one]

theorem Compatible.delta_finer (h : Compatible c e)
    (hd : entry (delta e) d ≠ 0) : Finer c d := by
  apply h.matching
  intro k
  by_contra he
  apply hd
  rw [entry,delta_apply]
  apply prod_eq_zero (mem_univ k)
  rw [basis_kronecker,if_neg he]

theorem Stable.remove_one (hr : Stable R) (hn : Fintype.card I ≤ 8)
    (hc : Paired c) :
    ∃ S : Mult I, Isotropic S ∧ entry (R-S) c = 0 ∧
      (∀ d, Paired d → entry R d = 0 → entry (R-S) d = 0) ∧
      (∀ d, Function.Injective d → Fintype.card I = 8 → entry (R-S) d = entry R d) := by
  obtain ⟨e,he⟩ := hc.index
  let S := entry R c • delta e
  have val (d) : entry (R-S) d = entry R d - entry R c * entry (delta e) d := rfl
  have ha := hc.bound
  refine ⟨S,(delta_invariant e).smul _,by rw [val,he.delta_self,mul_one,sub_self],?_,?_⟩
  · intro d hd hz
    rw [val]
    by_cases hh : entry (delta e) d = 0
    · rw [hh,mul_zero,sub_zero,hz]
    have hl := hd.bound
    have ht := (he.delta_finer hh).same (by omega)
    rw [← hr.same (by omega : (labels d).card ≤ 5) ht,hz,zero_mul,sub_zero]
  intro d hd h8
  have hz : entry (delta e) d = 0 := by
    by_contra hh
    have hb := (he.delta_finer hh).bound
    rw [labels_injective.mp hd] at hb
    omega
  rw [val,hz,mul_zero,sub_zero]

end
end Leech24.Symmetry
