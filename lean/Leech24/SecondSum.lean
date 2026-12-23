import Leech24.Average

/-!
# Character support after the second Poisson summation

This module carries out the regrouping in (22), proves the support
condition 2u ∈ N*, discards the remaining unit factor and checks the
constant. The two analytic Poisson identities are kept as explicit
inputs to the combined estimate.
-/

namespace Leech24
noncomputable section
open scoped RealInnerProductSpace
open Real (pi)

theorem integral.neg {a : ℝ} (ha : integral a) : integral (-a) := by
  obtain ⟨n, rfl⟩ := ha
  exact ⟨-n, by push_cast; rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {D N : Submodule ℤ V} {G X : Type*} [AddCommGroup G] [AddCommGroup X]
variable {T : TwoLifts D G}

theorem TwoLifts.gamma_double (T : TwoLifts D G) {u : V} (hu : u ∈ T.gamma) :
    u + u ∈ D := by
  obtain ⟨b, _, z, hz, rfl⟩ := hu
  rw [add_add_add_comm]
  exact D.add_mem (T.dbl b) (D.add_mem hz hz)

namespace Representatives
variable {R : Representatives T X}

/-- The three representative properties used in the second sum. -/
structure Presents (R : Representatives T X) (N : Submodule ℤ V) : Prop where
  mem : ∀ x, R.rep x ∈ N
  full : ∀ v ∈ N, ∃ x z, z ∈ D ∧ v = R.rep x + z
  add : ∀ x y, ∃ z ∈ D, R.rep (x + y) = R.rep x + R.rep y + z

variable (R) in
def character (u : V) (x : X) := phase (-⟪u + u, R.rep x⟫)

theorem Presents.char (p : R.Presents N) {u : V} (h : Dual D (u + u)) (x y : X) :
    R.character u (x + y) = R.character u x * R.character u y := by
  obtain ⟨z, hz, hx⟩ := p.add x y
  unfold character
  rw [hx, inner_add_right, inner_add_right, ← phase_add]
  apply phase_period
  convert (h _ hz).neg using 1
  ring

theorem Presents.trivial_iff (p : R.Presents N) {u : V} (h : Dual D (u + u)) :
    (∀ x, R.character u x = 1) ↔ Dual N (u + u) := by
  constructor
  · intro ha v hv
    obtain ⟨x, z, hz, rfl⟩ := p.full v hv
    rw [inner_add_right]
    refine integral.add ?_ (h _ hz)
    simpa only [neg_neg] using (phase_eq_one.mp (ha x)).neg
  · exact fun hu x => phase_eq_one.mpr (hu _ (p.mem x)).neg

variable [Fintype X]

open scoped Classical in
theorem Presents.sum (p : R.Presents N) {u : V} (h : Dual D (u + u)) :
    (∑ x, R.character u x) = if Dual N (u + u) then (Fintype.card X : ℂ) else 0 := by
  rw [character_sum _ (p.char h), ← p.trivial_iff h]
  split <;> rfl

def after (R : Representatives T X) (k₀ : V) (f : V → ℝ) (x : X) (u : T.gamma) :=
  (f u : ℂ) * phase ⟪k₀ - (R.rep x + R.rep x), (u : V)⟫

open scoped Classical in
def restricted (N : Submodule ℤ V) (T : TwoLifts D G) (f : V → ℝ) (u : T.gamma) :=
  if Dual N ((u : V) + (u : V)) then f u else 0

/-- This is a pointwise identity, before any infinite summation. -/
theorem Presents.collect (p : R.Presents N) (he : EvenSq (D : Set V)) (k₀ : V)
    (f : V → ℝ) (u : T.gamma) :
    ∑ x, R.after k₀ f x u =
      (Fintype.card X : ℂ) * (restricted N T f u : ℂ) * phase ⟪k₀, (u : V)⟫ := by
  classical
  have hh (x : X) : R.after k₀ f x u =
      ((f u : ℂ) * phase ⟪k₀, (u : V)⟫) * R.character u x := by
    unfold after character
    rw [inner_sub_left, sub_eq_add_neg, phase_add, inner_add_left, inner_add_left,
      real_inner_comm (R.rep x), mul_assoc]
  simp_rw [hh]
  rw [← Finset.mul_sum, p.sum (he.self_dual_subset (T.gamma_double u.property))]
  unfold restricted
  split <;> push_cast <;> ring

theorem Presents.support (p : R.Presents N) (he : EvenSq (D : Set V)) (k₀ : V)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {θ : ℝ} (hθ : HasSum (restricted N T f) θ) {a : X → ℂ}
    (ha : ∀ x, HasSum (R.after k₀ f x) (a x)) :
    ‖∑ x, a x‖ ≤ (Fintype.card X : ℝ) * θ := by
  classical
  refine (hasSum_sum (s := Finset.univ) (fun x _ => ha x)).norm_le_of_bounded
    (hθ.mul_left _) ?_
  intro u
  have hn : 0 ≤ restricted N T f u := by
    unfold restricted
    split
    · exact hf _
    · exact le_rfl
  rw [p.collect he k₀ f u, norm_mul, norm_phase, mul_one, norm_mul,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]

/-- Constant in (22) expressed using the positive square roots of
|det Z| and det Q. The exponents l and ℓ mean (d−ℓ)/2 and ℓ. -/
theorem combine_factors {p a z b q₀ r s t θ n Θ : ℝ} {l ℓ : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hz : 0 < z) (hq : 0 < q₀)
    (hb : b = z ^ 2 / (a ^ 12 * q₀))
    (h₁ : Θ = p ^ 12 / (2 * z) * s) (hc : s ≤ r * (1 / (2 : ℝ) ^ l))
    (h₂ : r = (2 / (2 : ℝ) ^ ℓ) * (b / p ^ 12) * t) (ht : t ≤ n * θ) :
    Θ ≤ n * (1 / (2 : ℝ) ^ (ℓ + l)) * (z / (a ^ 12 * q₀)) * θ := by
  rw [hb] at h₂
  rw [h₁]
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans
  rw [h₂]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity :
      0 ≤ 2 / (2 : ℝ) ^ ℓ * (z ^ 2 / (a ^ 12 * q₀) / p ^ 12)))
        (by positivity : 0 ≤ 1 / (2 : ℝ) ^ l)) (by positivity : 0 ≤ p ^ 12 / (2 * z))).trans
  rw [pow_add]
  apply le_of_eq
  field_simp

variable [Fintype G]

/-- From the two Fourier identities to (22). No inequality for averaged
phases or character support is assumed. -/
theorem torsion_bound (p : R.Presents N) (he : EvenSq (D : Set V))
    {a z b q₀ r θ : ℝ} {Θ s : ℂ} {l ℓ : ℕ}
    (ha : 0 < a) (hz : 0 < z) (hq : 0 < q₀) (hb : b = z ^ 2 / (a ^ 12 * q₀))
    (hc : ∀ k : Frequencies D, Fintype.card G =
      (T.asPhase he k.property).radical.card * 2 ^ (2 * l))
    {w : V → ℂ} (hs : HasSum (R.term w) s) (hr : HasSum (R.selected w) r)
    (h₁ : ‖Θ‖ = pi ^ 12 / (2 * z) * ‖s‖)
    {k₀ : V} {f : V → ℝ} {v : X → ℂ} (hf : ∀ t, 0 ≤ f t)
    (hθ : HasSum (restricted N T f) θ)
    (hv : ∀ x, HasSum (R.after k₀ f x) (v x))
    (h₂ : r = (2 / (2 : ℝ) ^ ℓ) * (b / pi ^ 12) * ‖∑ x, v x‖) :
    ‖Θ‖ ≤ (Fintype.card X : ℝ) * (1 / (2 : ℝ) ^ (ℓ + l)) * (z / (a ^ 12 * q₀)) * θ :=
  combine_factors Real.pi_pos ha hz hq hb h₁ (R.bound he hs hr hc) h₂
    (p.support he k₀ f hf hθ hv)

end Representatives
end
end Leech24
