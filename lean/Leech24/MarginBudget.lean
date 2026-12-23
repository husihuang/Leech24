import Leech24.FrameMargin

/-!
# The frame budget with the relaxed right-hand side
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

open Finset
variable {K : ℝ}

open Real (sqrt)
variable {z u p : Space} {t : Ax → ℝ} {σ : ℝ}
open Cycles
variable {S : Strain T} {c : ℝ}
theorem SignedMargin.gains {f : Ax → Space} (h : SignedMargin t σ c f)
    (hn : ∀ i, q (f i) = 1+t i) (d : Ax → ℝ) :
    ∑ i, gain σ (t i) (d i) ≤ 4*(σ+c) := by
  let y := fun i => d i • f i
  obtain ⟨ε,hε,hq⟩ := choose_signs y univ
  obtain ⟨p,hp,hh⟩ := h ε hε
  let a := ∑ i, ε i • y i
  have he : 4*⟪p,a⟫ = ∑ i, 2*d i*(t i+σ) := by
    unfold a
    rw [inner_sum,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : ε i ^ 2 = 1 := by rw [← sq_abs,hε,one_pow]
    unfold y
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm]
    calc
      _ = 2*d i*ε i*(2*⟪f i,p⟫) := by ring
      _ = 2*d i*(t i+σ) * ε i ^ 2 := by rw [hh]; ring
      _ = _ := by rw [he,mul_one]
  change q a ≤ _ at hq
  have hl := q_nonneg ((2:ℝ) • p-a)
  rw [q_sub,q_smul,real_inner_smul_left] at hl
  simp only [y,q_smul,hn] at hq
  unfold gain
  rw [sum_sub_distrib]
  linarith only [he,hl,hq,hp]


def Flex (t : Ax → ℝ) (σ c : ℝ) := ∀ d : Ax → ℝ, ∑ i, gain σ (t i) (d i) ≤ 4*(σ+c)

theorem Mild.budget (hc : Mild S c) (h : EightBasis w b)
    (hu : S.μ ≤ 1/20) (hl : c ≤ 0.00025) (hd : Lowest (changeQ T b) i σ) :
    Flex (changeQ T b) σ c :=
  (hc.control h hu hl hd).gains (by intro j; unfold changeQ; ring)

theorem Flex.constant (h : Flex t σ c) (he : ∑ i, t i = 24*μ) (hp : 0 < μ) :
    6*(μ+σ)^2 ≤ (σ+c)*(1+μ) := by
  have ha := h (fun _ => (μ+σ)/(1+μ))
  rw [gain_total he,gain] at ha
  field_simp at ha
  linarith

theorem Flex.trace (h : Flex t σ (0.005*μ)) (he : ∑ i, t i = 24*μ) (hp : 0 < μ)
    (hs : 0 ≤ σ+0.005*μ) : 22.88*μ ≤ 1 := by
  have ha := h.constant he hp
  have hh : 0 < σ+0.005*μ := by
    rcases hs.eq_or_lt with hh|hh
    · rw [← hh,zero_mul] at ha
      have hz : 0 < μ+σ := by linarith
      linarith only [ha,pow_pos hz 2]
    exact hh
  apply le_of_mul_le_mul_right _ hh
  linarith only [ha,sq_nonneg (0.995*μ - (σ+0.005*μ))]

theorem Flex.test (h : Flex t σ c) (hd : Lowest t i σ) (he : ∑ k, t k = 24*μ)
    (hne : i ≠ j) (u d : ℝ) :
    24*gain σ μ d + (gain σ (t j) u - gain σ (t j) d) - gain σ (-σ) d ≤ 4*(σ+c) := by
  let a := fun k => if k=i then (0:ℝ) else if k=j then u else d
  have hh := h a
  have hv (k : Ax) :
      gain σ (t k) (a k) = gain σ (t k) d +
      (if k=j then gain σ (t j) u - gain σ (t j) d else 0) -
      (if k=i then gain σ (-σ) d else 0) := by
    by_cases hi : k = i
    · subst k; rw [hd.first,if_neg hne,if_pos rfl,show a i = 0 from if_pos rfl]
      simp [gain]
    by_cases hj : k = j
    · subst k; rw [if_pos rfl,if_neg hi,show a j = u by simp [a,hi]]; ring
    simp [a,hi,hj]
  simp_rw [hv] at hh
  rw [sum_sub_distrib,sum_add_distrib,gain_total he,
    sum_ite_eq',if_pos (mem_univ _),sum_ite_eq',if_pos (mem_univ _)] at hh
  exact hh


end
end Leech24.Rigidity
