import Leech24.FrameDisplacement
import Leech24.SignAverage

/-!
# Using a single favorable sign pattern to control every test vector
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

def gain (σ t c : ℝ) := 2*c*(t+σ) - c^2*(1+t)

theorem SignedControl.gains {f : Ax → Space} (h : SignedControl t σ f)
    (hn : ∀ i, q (f i) = 1+t i) (c : Ax → ℝ) :
    ∑ i, gain σ (t i) (c i) ≤ 4*σ := by
  let y := fun i => c i • f i
  obtain ⟨ε,hε,hq⟩ := choose_signs y univ
  obtain ⟨p,hp,hh⟩ := h ε hε
  let a := ∑ i, ε i • y i
  have he : 4*⟪p,a⟫ = ∑ i, 2*c i*(t i+σ) := by
    unfold a
    rw [inner_sum,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : ε i ^ 2 = 1 := by rw [← sq_abs,hε,one_pow]
    unfold y
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm]
    calc
      _ = 2*c i*ε i*(2*⟪f i,p⟫) := by ring
      _ = 2*c i*(t i+σ) * ε i ^ 2 := by rw [hh]; ring
      _ = _ := by rw [he,mul_one]
  change q a ≤ _ at hq
  have hl := q_nonneg ((2:ℝ) • p-a)
  rw [q_sub,q_smul,real_inner_smul_left] at hl
  simp only [y,q_smul,hn] at hq
  unfold gain
  rw [sum_sub_distrib]
  linarith only [he,hl,hq,hp]

def Budget (t : Ax → ℝ) (σ : ℝ) := ∀ c : Ax → ℝ, ∑ i, gain σ (t i) (c i) ≤ 4*σ

theorem EightBasis.budget (h : EightBasis w b) (S : Strain T)
    (hu : S.μ < 1/40) (hc : DeformedCover T) (hd : Deficit (changeQ T b) i σ) :
    Budget (changeQ T b) σ :=
  (h.signed S hu hc hd).gains (by intro j; unfold changeQ; ring)

theorem gain_total (he : ∑ i, t i = 24*μ) (σ c : ℝ) :
    ∑ i, gain σ (t i) c = 24*gain σ μ c := by
  simp only [gain,sum_sub_distrib,← Finset.mul_sum,sum_add_distrib,he,
    sum_const,nsmul_eq_mul,card_univ,show Fintype.card Ax = 24 from Fintype.card_fin _]
  push_cast; ring

theorem Budget.constant (h : Budget t σ) (he : ∑ i, t i = 24*μ) (hp : 0 < μ) :
    6*(μ+σ)^2 ≤ σ*(1+μ) := by
  have ha := h (fun _ => (μ+σ)/(1+μ))
  rw [gain_total he,gain] at ha
  field_simp at ha
  linarith

theorem Budget.strict (h : Budget t σ) (hd : Deficit t i σ)
    (he : ∑ i, t i = 24*μ) (hp : 0 < μ) : 0 < σ := by
  rcases hd.nn.eq_or_lt with hz|hz
  · have ha := h.constant he hp
    rw [← hz] at ha
    nlinarith [pow_pos hp 2]
  exact hz

theorem Budget.trace (h : Budget t σ) (hd : Deficit t i σ)
    (he : ∑ i, t i = 24*μ) (hp : 0 < μ) : μ ≤ 1/23 := by
  apply le_of_mul_le_mul_right _ (h.strict hd he hp)
  nlinarith [h.constant he hp,sq_nonneg (μ-σ)]

end
end Leech24.Rigidity
