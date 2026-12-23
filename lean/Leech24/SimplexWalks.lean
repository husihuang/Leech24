import Leech24.SimplexCenter
import Leech24.Sampling

/-!
# The second, third and fourth traces of the cycle Laplacian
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

variable {f : Aut → ℝ} {r : Ax → ℝ} {a s : ℝ}

def steps (k : ℕ) (i j : Fin 25) :=
  path (fun _ => (1:ℤ)) Cycles.edge k i j

theorem steps_rotate (k : ℕ) (p i j : Fin 25) :
    steps k (p+i) (p+j) = steps k i j := by
  induction k generalizing i j with
  | zero => exact shift_edge p i j
  | succ k ih =>
    change (∑ h, 1 * Cycles.edge (p+i) h * steps k h (p+j)) =
      ∑ h, 1 * Cycles.edge i h * steps k h j
    rw [← Equiv.sum_comp (Equiv.addLeft p)]
    exact sum_congr rfl fun h _ => by
      change 1 * Cycles.edge (p+i) (p+h) * steps k (p+h) (p+j) = _
      rw [shift_edge,ih]

theorem closed_diag (k : ℕ) :
    closed (fun _ => (1:ℤ)) (@Cycles.edge 25 _) k = 25 * steps k 0 0 := by
  have he (i : Fin 25) : steps k i i = steps k 0 0 := by
    simpa only [add_zero] using steps_rotate k i 0 0
  change (∑ i, (1:ℤ) * steps k i i) = _
  simp [he]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 48000 in
theorem step_count : steps 1 0 0 = 6 ∧ steps 2 0 0 = 20 ∧ steps 3 0 0 = 70 := by
  decide +kernel

theorem trace25 : Traces (fun _ => (1:ℤ)) (@Cycles.edge 25 _) = ⟨150,500,1750⟩ := by
  rw [Traces,closed_diag,closed_diag,closed_diag,
    step_count.1,step_count.2.1,step_count.2.2]
  rfl

theorem moment25 (b : OrthonormalBasis Ax ℝ Space) (hd : ∑ i, d i = 0) :
    Moments d (11/150) (-1/4500) (307/900000)
      (siteValue b d (Symmetry.weight 25 .all) Y) := by
  have hg : GramOf Y (castMat Cycles.edge) := by
    intro i j
    simpa only [gram,if_true] using hole25.metric 0 i 0 j
  have hh := site_moments b hd (weight_sum 25 .all) hg Yq
  have he : raw (Symmetry.weight 25 .all) (castMat Cycles.edge) =
      Triplet.toData ⟨150,500,1750⟩ 25 := checked_traces trace25 _
  rw [he] at hh
  norm_num [Data.p2,Data.p3,Data.p4,Triplet.toData] at hh ⊢
  exact hh

end
end Leech24.Simplex
