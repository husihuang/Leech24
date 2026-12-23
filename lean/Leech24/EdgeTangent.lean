import Leech24.EdgeLinear

/-!
# The edge tangent estimate with a logarithmic volume term
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Diagram
variable (P : Diagram) {i j : Node}

open Real MeasureTheory

def F (i j : Node) := P.V i j ^ (p+1) / P.U i j ^ p
def eScaled (i j : Node) := scaleGram (P.eGram i j) (P.eScale i j)
def eValue (i j : Node) (z : ℝ) := P.F i j * P.eProd i j * z^(-p)

theorem F_pos (i j : Node) : 0 < P.F i j :=
  div_pos (rpow_pos_of_pos (P.V_pos i j) _) (rpow_pos_of_pos (P.U_pos i j) _)

theorem eValue_pos (h : i ≠ j) {z : ℝ} (hz : 0 < z) : 0 < P.eValue i j z :=
  mul_pos (mul_pos (P.F_pos i j) (P.eProd_pos h)) (rpow_pos_of_pos hz _)

theorem edge_log (h : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    log (P.eProd i j) + p*(log (P.V i j / P.U i j)-log y) ≤
    log (P.eValue i j x) - log (P.V i j) := by
  have hu := P.U_pos i j
  have hv := P.V_pos i j
  have he := P.eProd_pos h
  have hf := P.F_pos i j
  rw [log_div hv.ne' hu.ne',eValue,log_mul (mul_pos hf he).ne' (rpow_pos_of_pos hx _).ne',
    log_mul hf.ne' he.ne',F,log_div (rpow_pos_of_pos hv _).ne' (rpow_pos_of_pos hu _).ne',
    log_rpow hv,log_rpow hu,log_rpow hx]
  have hp := log_le_log hx hy
  unfold p
  linarith

theorem rescaled_loss (h : i ≠ j) (e : EdgeMom) :
    ζ*P.energy i j - 0.005*P.restH i j + (1.06*0.783*0.36^2)*P.energy i j ≤
    p*(P.midRatio e.k e.c e.j₀ i j -
      second (rest i j) (e.α/23) (e.β/23) (P.eScaled i j)) := by
  have he : 23*second (rest i j) (e.α/23) (e.β/23) (P.eScaled i j) =
      cutForm (rest i j) (P.edgeT e i j) (P.eScale i j) (P.eScale i j) :=
    second_scaled _ _ _ _
  unfold eScale at he
  rw [cut_expand _ (P.edgeT_symm e i j) (P.ell i j) 0.36,P.base_T h e] at he
  unfold p ζ
  linarith only [he,P.ell_gain h e,P.ell_quadratic h e,P.energy_nonneg i j]

theorem edge_tangent (h : i ≠ j) (e : EdgeMom) :
    P.edgeLower e.k e.c e.j₀ i j ≤
      (p+1)*P.V i j + P.V i j*log (P.eProd i j) -
      p*P.U i j*second (rest i j) (e.α/23) (e.β/23) (P.eScaled i j) := by
  have he := mul_le_mul_of_nonneg_left (P.rescaled_loss h e) (P.U_pos i j).le
  unfold edgeLower tangent
  linarith only [he,P.volume_term h]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem edge_A6 (h : i ≠ j) (e : EdgeMom) (M : Moments ν (rest i j) (e.α/23) (e.β/23))
    {z : Ω → ℝ} (hz : ∀ᵐ t ∂ν, 0 < z t)
    (hp : ∀ᵐ t ∂ν, z t ≤ M.ratio (P.eScaled i j) t)
    (hi : Integrable (fun t => P.eValue i j (z t)) ν) :
    P.edgeLower e.k e.c e.j₀ i j ≤ ∫ t, P.eValue i j (z t) ∂ν := by
  have hu := P.U_pos i j
  have hv := P.V_pos i j
  have ht := tangent_integral (d := log (P.eProd i j)) hv (div_pos hv hu)
    (by norm_num [p] : 0 ≤ p) (Z := M.ratio (P.eScaled i j))
    (by filter_upwards [hz,hp] with t ht ht' using ht.trans_le ht')
    (Y := fun t => P.eValue i j (z t))
    (by filter_upwards [hz] with t ht using P.eValue_pos h ht)
    (M.integrable _) hi (by filter_upwards [hz,hp] with t ht ht' using P.edge_log h ht ht')
  rw [M.mean,show P.V i j * p / (P.V i j / P.U i j) = p*P.U i j by field_simp] at ht
  exact (P.edge_tangent h e).trans (by linarith)

end Diagram

end
end Leech24.Angle
