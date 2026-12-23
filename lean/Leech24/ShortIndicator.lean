import Leech24.SignFiber

/-!
# The short-vector indicator and its series on the whole lattice
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {U V : AddSubgroup G}
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)
variable [Fintype G]

theorem size_eq : Nat.card {r // m.ok r} = 2 * size m.S := by
  rw [← Nat.card_congr m.sign_pair,Nat.card_prod,show Nat.card Bool = 2 by simp,
    Nat.card_eq_fintype_card,Fintype.card_subtype,mul_comm,size]

theorem sum_indicator :
    HasSum ({r | m.ok r}.indicator (fun _ => (1:ℝ))) (2*(size m.S:ℝ)) := by
  rw [← hasSum_subtype_iff_indicator]
  change HasSum (fun _ : {r // m.ok r} => (1:ℝ)) _
  rw [← m.sign_pair.hasSum_iff]
  change HasSum (fun _ : {x // m.S x} × Bool => (1:ℝ)) _
  have h := hasSum_fintype (fun _ : {x // m.S x} × Bool => (1:ℝ))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_subtype,
    nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat,mul_comm] at h
  exact h

end Model

end
end Leech24.Short
