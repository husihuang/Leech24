import Leech24.ColumnVolume
import Leech24.TransverseBasis

/-!
# The factor 24 in the second identity of (A2)
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Frame Dirichlet MeasureTheory Set Metric
variable {w : Node → Space} {P : Diagram} {i j : Node}

variable (hw : AffineIndependent ℝ w) (h : i ≠ j) (e : Fin 23 ≃ rest i j)

def edgeCols := cols (turn (w j-w i)) (vMap hw (edgeFirst h e))
def normalCols := cols (LinearIsometryEquiv.refl ℝ Cross) (eMap hw h e)

theorem first_col (k : Fin 24) :
    edgeCols hw h e k 0 = if k = 0 then ‖w j-w i‖ else 0 := by
  rw [edgeCols,cols_apply,full_apply]
  simp [turn_edge,EuclideanSpace.single_apply]

theorem sub_cols :
    (edgeCols hw h e).submatrix Fin.succ Fin.succ = normalCols hw h e := by
  ext k l
  rw [Matrix.submatrix_apply,edgeCols,normalCols,cols_apply,cols_apply]
  change dropEdge (w j-w i) (vMap hw (edgeFirst h e)
    (fun a => if a = l.succ then 1 else 0)) k =
      eMap hw h e (fun a => if a = l then 1 else 0) k
  rw [full_apply,eMap_apply,map_add,map_smul,drop_self,smul_zero,zero_add,map_sum]
  simp only [map_smul,Fin.succ_inj]

theorem axis_det {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (h0 : ∀ k, A k 0 = if k = 0 then d else 0)
    (hb : A.submatrix Fin.succ Fin.succ = B) :
    A.det = d * B.det := by
  rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
  · simp [h0,hb]
  · intro b _ hne
    rw [h0,if_neg hne,mul_zero,zero_mul]
  · simp

theorem axis_volume {n : ℕ} [NeZero n]
    (F : Chart (n+1)) (G : Chart n)
    (U : Coord (n+1) ≃ₗᵢ[ℝ] Coord (n+1)) (V : Coord n ≃ₗᵢ[ℝ] Coord n)
    (d : ℝ) (hd : 0 ≤ d)
    (h0 : ∀ k, cols U F k 0 = if k = 0 then d else 0)
    (hb : (cols U F).submatrix Fin.succ Fin.succ = cols V G) :
    d * volume.real (G '' simplex (Fin n)) =
    ((n+1:ℕ):ℝ) * volume.real (F '' simplex (Fin (n+1))) := by
  rw [cols_volume V,cols_volume U,axis_det _ _ _ h0 hb,abs_mul,abs_of_nonneg hd,
    Nat.factorial_succ,Nat.cast_mul]
  field_simp

theorem edge_volume :
    ‖w j-w i‖ * volume.real (eMap hw h e '' simplex (Fin 23)) =
    24 * volume.real (vMap hw (edgeFirst h e) '' simplex (Fin 24)) := by
  have he := axis_volume (n := 23) (vMap hw (edgeFirst h e)) (eMap hw h e)
    (turn (w j-w i)) (LinearIsometryEquiv.refl ℝ Cross) _ (norm_nonneg (w j-w i))
    (first_col hw h e) (sub_cols hw h e)
  rw [show ((23+1:ℕ):ℝ) = 24 by norm_num] at he
  exact he

end
end Leech24.Tiling
