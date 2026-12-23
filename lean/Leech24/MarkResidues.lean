import Leech24.MarkTorus

/-!
# The two residues that determine each cycle's contribution to membership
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

def firstSum (f : Fin n → ℕ) := ∑ i, f i * i.val
def chooseSum (f : Fin n → ℕ) := ∑ i, f i * i.val.choose 2

omit [NeZero n] in
theorem smul_reduce {A : Type*} [AddCommGroup A] {x : A}
    (hx : n • x = 0) (d : ℕ) : (d%n) • x = d • x := by
  conv => rhs; lhs; rw [← Nat.mod_add_div d n]
  rw [add_smul,mul_comm n,mul_smul,hx,smul_zero,add_zero]

theorem row_residue (H : Hole Standard.Λ (Fin r) (Fin n)) (hf : Family r n)
    (a : Fin r) (f : Fin n → ℕ) (he : ∑ i, f i = k) :
    ∑ i, f i • residue H a i = k • residue H a 0 +
      (firstSum f % n) • slope (residue H a) -
      (chooseSum f % n) • Standard.Λ.mkQ H.center := by
  have hc := center_torsion H
  have hv := slope_torsion hf (residue_diff H hf a) hc
  rw [smul_reduce hv,smul_reduce hc,firstSum,chooseSum,← he,
    sum_smul,sum_smul,sum_smul,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hh := interpolate (residue_diff H hf a) i.val
  rw [show Fin.ofNat n i.val = i by ext; simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]] at hh
  rw [hh,smul_sub,smul_add,mul_smul,mul_smul]

def remainderSum (H : Hole Standard.Λ (Fin r) (Fin n)) (k : ℕ)
    (m : Fin r → Fin n → ℕ) : Torus :=
  Standard.Λ.mkQ H.center +
    ∑ a, (k • residue H a 0 + (firstSum (m a) % n) • slope (residue H a) -
      (chooseSum (m a) % n) • Standard.Λ.mkQ H.center)

theorem membership_iff (hf : Family r n) (hm : balancedMarks m k) :
    H.center + reconstruct H m ∈ Standard.Λ ↔ remainderSum H k m = 0 := by
  have h : reconstruct H m = ∑ a, ∑ i, m a i • markVec H a i := by
    simp only [reconstruct,ExteriorBounds.dualSum,markVec,smul_neg,sum_neg_distrib,Nat.cast_smul_eq_nsmul]
  rw [← mk_zero,map_add,h,map_sum,remainderSum]
  have hh (a : Fin r) := row_residue H hf a (m a) (hm a)
  simp only [← hh]
  simp only [map_sum,map_nsmul,residue]

end
end Leech24.Intrusion
