import Leech24.OrbitProducts
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Rotationally invariant expectations are equal to a shell average
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {g : Aut} {H : Bil} {A B C D : ℝ}

open Submodule

theorem same_radius (hx : q x = q y) : ‖x‖ = ‖y‖ := by
  unfold q at hx
  nlinarith [norm_nonneg x,norm_nonneg y]

def mirror (x y : Space) : Rot :=
  (Submodule.span ℝ {x-y})ᗮ.reflection

theorem mirror_move (h : q x = q y) : mirror x y x = y :=
  Submodule.reflection_sub (same_radius h)

theorem mirror_fixed (hx : ⟪z,x⟫ = ⟪z,y⟫) : mirror x y z = z := by
  apply reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,sub_eq_zero]
  exact hx

theorem shell_mem (g : Aut) (x : Space) : g.val x ∈ shell4 ↔ x ∈ shell4 := by
  simp only [shell4,mem_sphere,iso_q]
  exact and_congr (act_mem g x).symm Iff.rfl

theorem avg_acted (g : Aut) (f : Space → ℝ) : avg (fun x => f (g.val x)) = avg f := by
  unfold avg
  congr 1
  refine sum_bij' (fun z _ => g.val z) (fun z _ => g.val.symm z)
    (fun z hz => (shell_mem g z).mpr hz)
    (fun z hz => (shell_mem g (g.val.symm z)).mp (by simpa))
    (fun _ _ => g.val.symm_apply_apply _) (fun _ _ => g.val.apply_symm_apply _) ?_
  intro z _
  simp only [unitPt,map_smul]

theorem av_eq_avg (f : Space → ℝ) (hx : q x = 1)
    (hi : ∀ e : Rot, av (fun g => f (g.val (e x))) = av (fun g => f (g.val x))) :
    av (fun g => f (g.val x)) = avg f := by
  have he (z) (hz : z ∈ shell4) :
      av (fun g => f (g.val (unitPt z))) = av (fun g => f (g.val x)) := by
    have h := hi (mirror x (unitPt z))
    rwa [mirror_move (hx.trans (unit_q hz).symm)] at h
  calc
    _ = avg (fun y => av (fun g => f (g.val y))) := by
      conv_lhs => rw [← avg_const (av _)]
      unfold avg
      rw [sum_congr rfl (fun z hz => (he z hz).symm)]
    _ = av (fun g => avg (fun y => f (g.val y))) := by
      unfold avg
      rw [av_div,av_sum shell4 (fun g z => f (g.val (unitPt z)))]
    _ = _ := by simp_rw [avg_acted]; rw [av_const]

theorem shell_power (b : OB) (d : Ax → ℝ) (hx : q x = 1) (hn : n ≤ 4) :
    av (fun g => valQ (bil b d) x g ^ n) = avg (fun v => quad b d v ^ n) := by
  simp only [valQ_eq]
  apply av_eq_avg (fun v => quad b d v ^ n) hx
  intro e
  simpa only [cross,bil_diag] using av_power (bil_sym b d) hn x x e

open Matrix
open scoped Matrix

theorem shell_triple (b : OB) (d r : Ax → ℝ) (hx : q x = 1) :
    av (fun g => valQ (bil b r) x g * valQ (bil b d) x g ^ 2) =
      avg (fun v => quad b r v * quad b d v ^ 2) := by
  simp only [valQ_eq]
  apply av_eq_avg (fun v => quad b r v * quad b d v ^ 2) hx
  intro e
  let L : Fin 3 → Bil := ![bil b r,bil b d,bil b d]
  have hs (k) : Sym (L k) := by fin_cases k <;> exact bil_sym _ _
  simpa [Fin.prod_univ_succ,L,cross,bil_diag,sq] using
    av_product L hs (by simp) (fun _ => x) (fun _ => x) e

end
end Leech24.Symmetry
