import Leech24.BlockReflection
import Leech24.SiteTest

/-!
# Exact integer membership tests for images under the sextet involution
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

open Cycles

def twiceImage (z : ZVec) : ZVec := fun i =>
  ∑ u, coef i (seat (tetrad i) u) * z (seat (tetrad i) u)

def target (z : ZVec) : ZVec := fun i => twiceImage z i / 2

def Pass (z : ZVec) := (∀ i, 2*target z i = twiceImage z i) ∧ CheckSite (target z)

instance (z : ZVec) : Decidable (Pass z) := by unfold Pass; infer_instance

theorem Pass.image {z : ZVec} (h : Pass z) : U (iv z) = iv (target z) := by
  ext i
  change turn (iv z) i = _
  rw [turn_apply,seat_sum,sum_eq_single (tetrad i)]
  · rw [iv_at]
    have he := congrArg (fun x : ℤ => (x:ℝ)) (h.1 i)
    simp only [Int.cast_mul,Int.cast_ofNat,twiceImage,Int.cast_sum] at he
    rw [← mul_right_inj' (show (2:ℝ) ≠ 0 by norm_num),he,mul_sum]
    exact sum_congr rfl (fun j _ => by rw [iv_at]; ring)
  · intro b _ hb
    exact sum_eq_zero (fun _ _ => by simp [coef,Ne.symm hb])
  simp

theorem Pass.moves {b c z} (h : Pass (leechNum b c z)) :
    U ((b:ℝ) • quarter 0 + half c + iv z) ∈ Model polynomialCode := by
  rw [model_iff,← map_smul,← leechPoint_eq,leechPoint,map_smul,h.image,← standard_set]
  exact site_mem _ h.2

end
end Leech24.Symmetry
