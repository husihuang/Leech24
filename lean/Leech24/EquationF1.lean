import Leech24.FullSpectrum
import Leech24.RankOneFamily

/-!
# The deformation theorem and both lines of (F1), stated with the ordinary covering radius
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

variable {P : Row} {Y : Band} {a k x y z i j ε₀ ρ : ℚ}
variable {M : Mode}

open Stability Packing Extraction

theorem image_cover (T : Space ≃L[ℝ] Space) :
    CoversSq (T '' (Standard.Λ : Set Space)) (coveringRadius (deform T)^2) := by
  have he : T '' (Standard.Λ : Set Space) = (deform T : Set Space) := by
    ext y
    obtain ⟨x,rfl⟩ := T.surjective y
    constructor
    · rintro ⟨z,hz,he⟩
      rw [← he]
      exact (deform_carries T z).mp hz
    exact fun hx => ⟨x,(deform_carries T x).mpr hx,rfl⟩
  rw [he]
  exact covering_sq_le.mp le_rfl

theorem rigidity (T : Space ≃L[ℝ] Space) (hm : PackingMap T)
    (ht : (∑ i, q (T (basisVec i))) ≤ 126/5) :
    Orthogonal T ∨ Real.sqrt 2 < coveringRadius (deform T) := by
  rcases trace_alternative hm with ho|hp
  · exact Or.inl ho
  right
  obtain ⟨S⟩ := strain_exists hm hp
  have hs : traceH T.toLinearMap ≤ 6/5 := by
    unfold traceH devDiag
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
      show Fintype.card Ax = 24 from Fintype.card_fin _]
    push_cast
    change (∑ i, q (T (basisVec i))) - 24*1 ≤ 6/5
    linarith only [ht]
  by_contra! hc
  have hb := pow_le_pow_left₀ (covering_nonneg (deform T)) hc 2
  rw [Real.sq_sqrt (by norm_num)] at hb
  apply full_rigidity S hs
  intro x
  obtain ⟨v,hv,hx⟩ := image_cover T x
  exact ⟨v,hv,hx.trans hb⟩

theorem equation_F1 (T : Space ≃L[ℝ] Space) (hm : PackingMap T) :
    let t := traceH T.toLinearMap
    let R := coveringRadius (deform T)
    0 ≤ t ∧ (t = 0 ↔ Orthogonal T) ∧
    (0 < t → t ≤ 6/5 → 2+distortion T/3600 ≤ 2+t/2400 ∧ 2+t/2400 < R^2) ∧
    (0 < t → t ≤ 24/101 → 2+distortion T/720 ≤ 2+t/480 ∧ 2+t/480 < R^2) := by
  refine ⟨trace_nonneg hm,trace_zero_iff hm,?_,?_⟩
  · intro hp hu
    obtain ⟨S⟩ := strain_exists hm hp
    have hh := full_F1 S hu (image_cover T)
    constructor <;> linarith only [S.trace,Simplex.equation_F1_scale S,hh.1]
  intro hp hu
  obtain ⟨S⟩ := strain_exists hm hp
  have hh := eq_F1_small S hu (image_cover T)
  constructor <;> linarith only [S.trace,Simplex.equation_F1_scale S,hh.1]

end
end Leech24.SpectrumGrid
