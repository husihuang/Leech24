import Leech24.CycleInterpolate

/-!
# Second differences of inverse Laplacian columns in the lattice quotient
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}

abbrev Torus := Space ⧸ Standard.Λ

def markVec (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (i : Fin n) :=
  -dual H a i

def residue (H : Hole Standard.Λ (Fin r) (Fin n)) (a : Fin r) (i : Fin n) : Torus :=
  Standard.Λ.mkQ (markVec H a i)

theorem second_diff (H : Hole Standard.Λ (Fin r) (Fin n)) (hf : Family r n)
    (a : Fin r) (i : Fin n) :
    markVec H a (i+1) - markVec H a i - (markVec H a i - markVec H a (i-1)) =
      H.y a i := by
  have h : dual H a i + dual H a i - dual H a (i-1) - dual H a (i+1) =
      ∑ j, lap (green j) i • H.y a j := by
    simp only [dual,← sum_add_distrib,← sum_sub_distrib,← add_smul,← sub_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [hf.sym i,hf.sym (i-1),hf.sym (i+1),lap,two_mul]
  rw [markVec,markVec,markVec,← show ∑ j, lap (green j) i • H.y a j = H.y a i from by
    simp [hf.laplacian,sub_smul,ite_smul,sum_sub_distrib,← smul_sum,H.balanced],← h]
  abel

theorem mk_zero (x : Space) : Standard.Λ.mkQ x = 0 ↔ x ∈ Standard.Λ :=
  by rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

theorem residue_diff (H : Hole Standard.Λ (Fin r) (Fin n)) (hf : Family r n)
    (a : Fin r) (i : Fin n) :
    residue H a (i+1)-residue H a i - (residue H a i-residue H a (i-1)) =
      -Standard.Λ.mkQ H.center := by
  simp only [residue,← map_sub,second_diff H hf]
  rw [eq_neg_iff_add_eq_zero,← map_add,add_comm,mk_zero]
  exact H.site a i

omit [NeZero n] in
theorem center_torsion (H : Hole Standard.Λ (Fin r) (Fin n)) :
    n • Standard.Λ.mkQ H.center = 0 := by
  rw [← map_nsmul,mk_zero]
  have he := Standard.Λ.sum_mem (t := univ) (fun i _ => H.site 0 i)
  simpa only [sum_add_distrib,H.balanced,sum_const,card_univ,Fintype.card_fin,add_zero] using he

theorem slope_zero (H : Hole Standard.Λ (Fin r) (Fin n)) (hf : Family r n) (a : Fin r) :
    n • (markVec H a 1 - markVec H a 0) ∈ Standard.Λ := by
  rw [← mk_zero,map_nsmul,map_sub]
  exact slope_torsion hf (residue_diff H hf a) (center_torsion H)

end
end Leech24.Intrusion
