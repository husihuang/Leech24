import Leech24.Allowable
import Leech24.AveragedObstruction
import Leech24.SimplexAxis

/-!
# The empty sphere of the displaced simplex, uniformly over its orbit
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

open Rigidity ExteriorBounds Stability
variable {H : Hole Standard.Λ (Fin 1) (Fin 25)} {R : ℝ}

def LocalRange (P : Space ≃L[ℝ] Space) :=
  relativeSize P ≤ allowance 25 (atom (0:Fin 1))

theorem local_range (hs : anisotropy P ≤ lambda P / 175) : LocalRange P := by
  have he := (constants25 0).2.2.2.2.2
  have hh : (1:ℝ)/175 ≤ allowance 25 (atom (0:Fin 1)) :=
    le_of_sq_le_sq (by rw [he]; norm_num) (shape25.allowance_pos (atom_prob 0)).le
  exact le_trans ((div_le_iff₀ (lambda_pos P)).mpr (by linarith only [hs])) hh

theorem eq_F7 (hg : IsGram H.y) (hs : LocalRange P) :
    ∃ v, Equalizes H P v ∧
      radius H P v 0 = 2 * lambda P + ⟪traceless P,cycleMoment H 0⟫ + q v ∧
      ∀ x ∈ Standard.Λ, radius H P v 0 ≤ q (P H.center + v - P x) := by
  obtain ⟨v,hv,_⟩ := shape25.center hg P
  refine ⟨v,hv,equation_F11 _ _ _ _,fun x hx => ?_⟩
  rw [q_sub_comm,show P x - (P H.center + v) = P (x - H.center) - v by rw [map_sub,sub_sub]]
  change radius H P v 0 ≤ distanceSq P v (x - H.center)
  by_cases he : ∃ a i, x - H.center = H.y a i
  · obtain ⟨a,i,he⟩ := he
    rw [he,hv,Subsingleton.elim a (0:Fin 1)]
  push_neg at he
  exact (shape25.all_cycles hg hv hs (x := x - H.center)
    ⟨by simpa using hx,he⟩).1

def orientation (P : Space ≃L[ℝ] Space) (g : Aut) :=
  ⟪traceless P,cycleMoment (transport hole25.hole g) 0⟫

theorem covering_bound (hs : LocalRange P)
    (hc : CoversSq (P '' (Standard.Λ : Set Space)) R) (g : Aut) :
    2*lambda P + orientation P g ≤ R := by
  obtain ⟨v,_,he,hv⟩ := eq_F7 (H := transport hole25.hole g)
    (transport_gram hole25.metric g) hs
  obtain ⟨_,⟨x,hx,rfl⟩,hh⟩ := hc (P (transport hole25.hole g).center + v)
  have ht := (hv x hx).trans hh
  rw [he] at ht
  exact le_trans (le_add_of_nonneg_right (q_nonneg _)) ht

theorem orientation_eq (P : Space ≃L[ℝ] Space) (g : Aut) :
    orientation P g = mean fun i => q (P (g.val (Y i))) - 2*lambda P := by
  rw [orientation,cycleMoment_inner]
  apply congrArg mean
  funext i
  rw [eval_traceless,(transport hole25.hole g).radius,mul_comm (lambda P)]
  rfl

end
end Leech24.Simplex
