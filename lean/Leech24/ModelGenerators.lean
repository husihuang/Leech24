import Leech24.AutGroup

/-!
# A finite generating test for the polynomial Leech model
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {M : Submodule ℤ Space}

theorem grid_generation
    (he : ∀ i, basisVec i - basisVec 0 ∈ M)
    (h0 : basisVec 0 + basisVec 0 ∈ M) (z : ZVec) (hz : 2 ∣ tot z) :
    iv z ∈ M := by
  obtain ⟨a,ha⟩ := hz
  have h := M.sum_mem (t := univ) (fun i _ => M.smul_mem (z i) (he i))
  have hv : ∑ i, z i • basisVec i = iv z := by
    simpa only [iv_at,Int.cast_smul_eq_zsmul] using (basis_sum (iv z))
  simp only [smul_sub,sum_sub_distrib,hv,← sum_smul,← tot_eq,ha,mul_comm (2:ℤ),
    mul_smul,two_smul] at h
  simpa only [sub_add_cancel] using M.add_mem h (M.smul_mem a h0)

theorem half_generation
    (hz : ∀ z, 2 ∣ tot z → iv z ∈ M)
    (hp : ∀ i, half (poly i) ∈ M) (c : Word) (hc : c ∈ polynomialCode) :
    half c ∈ M := by
  let D : BCode := {
    carrier := {c | c ∈ polynomialCode ∧ half c ∈ M}
    zero_mem' := ⟨polynomialCode.zero_mem,by simp⟩
    add_mem' := by
      rintro c d ⟨hc,ha⟩ ⟨hd,hb⟩
      refine ⟨polynomialCode.add_mem hc hd,?_⟩
      have h := M.sub_mem (M.add_mem ha hb) (hz (carry c d) (polynomial_golay.orth hc hd))
      rwa [half_add,add_sub_cancel_right] at h
    smul_mem' := by
      intro a c ha
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl|rfl
      · rw [zero_smul]; exact ⟨polynomialCode.zero_mem,by simp⟩
      rw [one_smul]; exact ha }
  have le : polynomialCode ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Submodule.subset_span (Set.mem_range_self i),hp i⟩
  exact (le hc).2

theorem model_generation
    (he : ∀ i, basisVec i - basisVec 0 ∈ M)
    (h0 : basisVec 0 + basisVec 0 ∈ M)
    (hp : ∀ i, half (poly i) ∈ M)
    (hs : shift ∈ M) (x : Space) (hx : x ∈ Model polynomialCode) : x ∈ M := by
  have hz := grid_generation he h0
  have hi (y) (hy : Frame.Inner polynomialCode y) : y ∈ M := by
    obtain ⟨c,hc,z,hz',rfl⟩ := hy
    exact M.add_mem (half_generation hz hp c hc) (hz z hz')
  rcases hx with hx|hx
  · exact hi _ hx
  obtain ⟨y,hy,rfl⟩ := outer_iff.mp hx
  exact M.add_mem hs (hi y hy)

end
end Leech24.Symmetry
