import Leech24.AddedSimplex

/-!
# A single projection controls every vertex and transverse edge sample
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Real
variable {w : Node → Space} {i j : Node} {P : Diagram}

def project : Big →ₗ[ℝ] Space where
  toFun v := √fac • v.fst
  map_add' v u := by simp only [WithLp.add_fst,smul_add]
  map_smul' t v := by simp only [WithLp.smul_fst,RingHom.id_apply,smul_comm (√fac) t]

theorem project_norm (v : Big) : q (project v) ≤ fac*q v := by
  change q (√fac • v.fst) ≤ _
  rw [q_smul,sq_sqrt fac_pos.le,first v]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (q_nonneg _)) fac_pos.le

theorem project_lift (w : Node → Space) (i : Node) : project (lift w i) = w i :=
  smul_inv_smul₀ (sqrt_pos.mpr fac_pos).ne' _

structure Fits (P : Diagram) (w : Node → Space) : Prop where
  data : ∃ u : Node → Big, P.Realizes u ∧ ∀ i j, project (u i-u j) = w i-w j
  length : ∀ i j, i ≠ j → q (w i-w j) = 2*(1+fac*P.x i j)

theorem exists_fit {y : Node → Space} (hr : ∀ k, q (y k) ≤ 1.0000005)
    (hm : ∀ i j, i ≠ j → 2 ≤ q (y i-y j))
    (he : ∀ i j, y i-y j = w i-w j) : ∃ P : Diagram, Fits P w := by
  let P := Diagram.ofSites (lift y) (lift_norm hr) (lift_min hm)
  have hp : P.Realizes (lift y) := Diagram.realizes_ofSites _ _
  refine ⟨P,⟨lift y,hp,fun i j => ?_⟩,fun i j h => ?_⟩
  · rw [map_sub,project_lift,project_lift,he]
  · have ht := hp i j h
    rw [lift_length h,he] at ht
    norm_num [fac,div_eq_mul_inv] at ht ⊢
    linarith only [ht]

open MeasureTheory Vertex
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {s : Finset Node} {a b μ : ℝ} {e : EdgeMom}

theorem sample_le (M : Moments ν s a b) (r : Node → Big) (z : Node → Space)
    (h : ∀ i, project (r i) = z i) (t : Ω) :
    q (linearSample M z t) ≤ fac*q (linearSample M r t) := by
  have he := project_norm (linearSample M r t)
  simp only [linearSample,map_sum,map_smul,h] at he
  exact he

theorem Fits.vertex (h : Fits P w) (M : Moments ν (others i) (μ/24) (ξ μ/24))
    {t : Ω} (ht : 0 ≤ M.den t) : P.vSample w M t / fac ≤ M.ratio (P.vGram i) t := by
  obtain ⟨u,hu,hp⟩ := h.data
  rw [hu.vSample_eq M,Diagram.vSample,Diagram.vSample,div_le_iff₀ fac_pos,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ ht
  have hh := sample_le M (P.vRay u i) (P.vRay w i)
    (fun k => by rw [Diagram.vRay,Diagram.vRay,map_smul,hp]) t
  linarith only [mul_le_mul_of_nonneg_left hh (by norm_num [C] : 0 ≤ C)]

theorem Fits.edge (h : Fits P w) (hij : i ≠ j)
    (M : Moments ν (rest i j) (e.α/23) (e.β/23))
    {t : Ω} (ht : 0 ≤ M.den t) : P.eSample w M t / fac ≤ M.ratio (P.eScaled i j) t := by
  obtain ⟨u,hu,hp⟩ := h.data
  rw [sample_ratio M (P.eRay u i j) 1 (fun _ hk _ hl => by
    rw [one_mul]; exact hu.edge hij hk hl) t,one_mul,Diagram.eSample,div_le_iff₀ fac_pos,
    div_mul_eq_mul_div,mul_comm _ fac]
  apply div_le_div_of_nonneg_right _ ht
  apply le_trans (perp_le _ _)
  refine sample_le M _ _ (fun k => ?_) _
  have hh {V : Type} [AddCommGroup V] [Module ℝ V] (a b c : V) :
      c - (1/2:ℝ) • (a+b) = (1/2:ℝ) • ((c-a)+(c-b)) := by module
  rw [Diagram.eRay,Diagram.eRay,Diagram.fromMid,Diagram.fromMid,hh,hh,map_smul,map_smul,
    map_add,hp,hp]

end
end Leech24.Lifted
