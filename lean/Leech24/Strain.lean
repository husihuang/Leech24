import Leech24.TraceZero
import Leech24.GolayPolynomial

/-!
# Positive trace and a normalized traceless spectral description
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

def PackingMap (T : Space ≃L[ℝ] Space) :=
  ∀ x ∈ Standard.Λ, x ≠ 0 → 4 ≤ q (T x)

def Orthogonal (T : Space ≃L[ℝ] Space) := ∀ x, q (T x) = q x

theorem PackingMap.shell (h : PackingMap T) {z} (hz : z ∈ shell4) :
    1 ≤ q (T (unitPt z)) := by
  obtain ⟨ha,he⟩ := mem_sphere.mp hz
  have hu := h z ha (by intro hh; rw [hh,q_zero] at he; norm_num at he)
  rw [unitPt,map_smul,q_smul]
  linarith

theorem quad_sub_one (b : OrthonormalBasis Ax ℝ Space) (d : Ax → ℝ) (x : Space) :
    quad b (fun i => d i-1) x = quad b d x - q x := by
  rw [← quad_one b]
  simp only [quad,sub_mul,Finset.sum_sub_distrib]

theorem trace_alternative (h : PackingMap T) :
    Orthogonal T ∨ 0 < traceH T.toLinearMap := by
  obtain ⟨b,r,hr⟩ := gram_decomp T.toLinearMap
  have hn (z) (hz : z ∈ shell4) : 0 ≤ quad b (fun i => r i - 1) (unitPt z) := by
    rw [quad_sub_one,← at_diag hr,unit_q hz]
    exact sub_nonneg.mpr (h.shell hz)
  rcases quad_strict b hn with he|he
  · have hh : r = fun _ => 1 := funext fun i => sub_eq_zero.mp (he i)
    left; intro x
    exact (at_diag hr x).trans (by rw [hh,quad_one])
  · exact Or.inr (hr.trace ▸ he)

theorem trace_zero_iff (h : PackingMap T) :
    traceH T.toLinearMap = 0 ↔ Orthogonal T := by
  constructor
  · exact fun ht => (trace_alternative h).resolve_right (not_lt.mpr ht.le)
  intro ho
  obtain ⟨b,r,hr⟩ := gram_decomp T.toLinearMap
  rw [← hr.trace]
  exact Finset.sum_eq_zero fun i _ => by
    rw [← hr.axis,show T.toLinearMap (b i) = T (b i) from rfl,ho,q,b.norm_eq_one,one_pow,sub_self]

theorem trace_nonneg (h : PackingMap T) : 0 ≤ traceH T.toLinearMap :=
  (trace_alternative h).elim (fun ho => ((trace_zero_iff h).mpr ho).ge) le_of_lt

def eigen (μ : ℝ) (d : Ax → ℝ) := fun i => 1 + μ*(1+d i)

structure Strain (T : Space ≃L[ℝ] Space) where
  basis : OrthonormalBasis Ax ℝ Space
  δ : Ax → ℝ
  μ : ℝ
  pos : 0 < μ
  sum_zero : ∑ i, δ i = 0
  trace : traceH T.toLinearMap = 24*μ
  diag : Diagonalizes T.toLinearMap basis (eigen μ δ)
  pack : PackingMap T

theorem strain_exists (hm : PackingMap T) (hh : 0 < traceH T.toLinearMap) :
    Nonempty (Strain T) := by
  obtain ⟨b,r,h⟩ := gram_decomp T.toLinearMap
  let μ := traceH T.toLinearMap / 24
  let d := fun i => (r i-1)/μ-1
  have hp : 0 < μ := by unfold μ; positivity
  refine ⟨b,d,μ,hp,?_,by unfold μ; ring,?_,hm⟩
  · unfold d
    rw [Finset.sum_sub_distrib,← Finset.sum_div,h.trace,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,show Fintype.card Ax = 24 from Fintype.card_fin _]
    push_cast
    unfold μ
    field_simp
    ring
  · have he : eigen μ d = r := by
      ext i
      unfold eigen d
      field_simp
      ring
    rw [he]; exact h

end
end Leech24.Rigidity
