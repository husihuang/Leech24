import Leech24.ProjectSimplex

/-!
# Vertex and projected edge integrals after regularization
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Real
variable {w : Node → Space} {i j : Node} {P : Diagram}

open MeasureTheory Angle.Vertex
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {a b α μ : ℝ} {A : Nodes} {B : Edges}

omit [IsProbabilityMeasure ν] in
theorem rescale {Y : Ω → ℝ} (h : ∀ᵐ t ∂ν, 0 < Y t) (u r : ℝ) :
    fac ^ r * (∫ t, u * Y t ^ (-r) ∂ν) = ∫ t, u * (Y t/fac) ^ (-r) ∂ν := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [Real.div_rpow ht.le fac_pos.le,Real.rpow_neg fac_pos.le,div_inv_eq_mul]
  ring

theorem vertex_shift (M : Moments ν (others i) (μ/24) (ξ μ/24)) {z : Ω → ℝ}
    (hz : ∀ᵐ t ∂ν, 0 < z t) (hZ : ∀ᵐ t ∂ν, z t ≤ M.ratio (P.vGram i) t)
    {R : ℝ} (ha : 0 < R) (he : R = ∫ t, P.vProd i * z t ^ (-12:ℝ) ∂ν) :
    P.vertexRaw μ i ≤ log R := by
  have hi : Integrable (fun t => P.vProd i * z t ^ (-12:ℝ)) ν := by
    by_contra hn; rw [integral_undef hn] at he; exact ha.ne' he
  have hb := tangent_integral (d := log (P.vProd i)-log R) ha one_pos
    (by norm_num : (0:ℝ) ≤ 12) (Z := M.ratio (P.vGram i))
    (by filter_upwards [hz,hZ] with t ht hu using ht.trans_le hu)
    (Y := fun t => P.vProd i * z t ^ (-12:ℝ))
    (by filter_upwards [hz] with t ht using mul_pos (P.vProd_pos i) (rpow_pos_of_pos ht _))
    (M.integrable _) hi (by
      filter_upwards [hz,hZ] with t ht hu
      rw [log_mul (P.vProd_pos i).ne' (rpow_pos_of_pos ht _).ne',log_rpow ht,log_one]
      linarith only [log_le_log ht hu])
  rw [M.mean,← he] at hb
  rw [P.vertexRaw_eq]
  apply le_of_mul_le_mul_left _ ha
  linarith

theorem Fits.vertex_raw (hw : Fits P w) (ha : P.vertexCone w ν μ A) (i : Node) :
    P.vertexRaw μ i ≤ log (fac^12 * A i) := by
  obtain ⟨hp,a,b,M,hn,ht,hq,he⟩ := ha i
  obtain ⟨h₁,h₂⟩ := vertex_coeff M hn ht
  let R := M.recast h₁ h₂
  have hg : ∀ᵐ t ∂ν, 0 < P.vSample w R t := by
    filter_upwards [hq,hn] with t h ht
    exact div_pos (mul_pos (by norm_num [C] : 0 < C) h) ht.1
  have hh : A i = ∫ t, P.vProd i * (P.vSample w R t)^(-12:ℝ) ∂ν := by
    rw [integral_const_mul]; exact he
  refine vertex_shift R (z := fun t => P.vSample w R t / fac)
    (by filter_upwards [hg] with t h using div_pos h fac_pos)
    (by filter_upwards [hn] with t h using hw.vertex R h.1.le)
    (mul_pos (pow_pos fac_pos _) hp) ?_
  rw [hh]
  have hr := rescale hg (P.vProd i) 12
  rw [Real.rpow_ofNat] at hr
  exact hr

theorem Fits.edge_data (hw : Fits P w) (he : EdgeTrace α) (hb : P.edgeCone w ν α B) :
    P.EdgeIntegral ν he.data (fun i j => fac^p * B i j) := by
  intro i j h
  obtain ⟨hp,a,b,M,hn,ht,hq,hb'⟩ := hb i j h
  obtain ⟨h₁,h₂⟩ := edge_coeff h M hn ht he
  let R := M.recast h₁ h₂
  have hg : ∀ᵐ t ∂ν, 0 < P.eSample w R t := by
    filter_upwards [hq,hn] with t h ht using div_pos h ht.1
  have hh : B i j = ∫ t, P.eValue i j (P.eSample w R t) ∂ν := by
    unfold Diagram.eValue
    rw [integral_const_mul]; exact hb'
  have hx : fac^p * B i j = ∫ t, P.eValue i j (P.eSample w R t / fac) ∂ν := by
    rw [hh]; exact rescale hg _ _
  refine ⟨R,fun t => P.eSample w R t / fac,?_,?_,?_,hx⟩
  · filter_upwards [hg] with t ht using div_pos ht fac_pos
  · filter_upwards [hn] with t ht using hw.edge h R ht.1.le
  · by_contra hf
    rw [integral_undef hf] at hx
    exact (mul_pos (rpow_pos_of_pos fac_pos _) hp).ne' hx

end
end Leech24.Lifted
