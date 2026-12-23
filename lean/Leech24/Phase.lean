import Leech24.Geometry
import Leech24.Walsh
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Phases of the shifted dual sums, (21)–(22)

The functions are genuinely complex-valued. Periods are checked against
the chosen convention exp(2πit). We separate the exponential identities
from Poisson summation, the only Fourier analytic step in (21).
-/

namespace Leech24
noncomputable section
open scoped RealInnerProductSpace
open Real (pi)
open Complex (I)

def integral (x : ℝ) := ∃ n : ℤ, x = n

theorem integral.add {a b : ℝ} (ha : integral a) (hb : integral b) : integral (a + b) := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  exact ⟨n + m, by push_cast; rfl⟩

theorem integral.sub {a b : ℝ} (ha : integral a) (hb : integral b) : integral (a - b) := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  exact ⟨n - m, by push_cast; rfl⟩

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (2 * pi * I))

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  rw [phase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem phase_eq_one {t : ℝ} : phase t = 1 ↔ integral t := by
  rw [phase, Complex.exp_eq_one_iff]
  have hn : (2 : ℂ) * pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by exact_mod_cast mul_right_cancel₀ hn hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; rfl⟩

theorem phase_period {s t : ℝ} (h : integral (s - t)) : phase s = phase t := by
  calc
    _ = phase ((s - t) + t) := by rw [sub_add_cancel]
    _ = _ := by rw [phase_add, phase_eq_one.mpr h, one_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {D : Submodule ℤ V} {x y z k c b : V}

def Dual (D : Submodule ℤ V) (k : V) := ∀ z ∈ D, integral ⟪k, z⟫

omit [InnerProductSpace ℝ V] in
theorem EvenSq.integer (he : EvenSq (D : Set V)) (hz : z ∈ D) : integral (q z) := by
  obtain ⟨n, hn⟩ := he _ hz
  exact ⟨2 * n, by push_cast; exact hn⟩

theorem EvenSq.self_dual_subset (he : EvenSq (D : Set V)) (hx : x ∈ D) : Dual D x := by
  intro y hy
  obtain ⟨m, hm⟩ := he _ (D.add_mem hx hy)
  obtain ⟨n, hn⟩ := he _ hx
  obtain ⟨l, hl⟩ := he _ hy
  refine ⟨m - n - l, ?_⟩
  push_cast
  linarith [q_add x y]

theorem Dual.add (hx : Dual D x) (hy : Dual D y) : Dual D (x + y) := by
  intro z hz
  rw [inner_add_left]
  exact (hx _ hz).add (hy _ hz)

theorem Dual.sub (hx : Dual D x) (hy : Dual D y) : Dual D (x - y) := by
  intro z hz
  rw [inner_sub_left]
  exact (hx _ hz).sub (hy _ hz)

/-- The modulation used before the first Fourier transform. -/
theorem modulate (he : EvenSq (D : Set V)) (h : y - x ∈ D) :
    phase (q y) = phase (2 * ⟪x, y⟫) * phase (-q x) := by
  rw [← phase_add]
  apply phase_period
  rw [show q y - (2 * ⟪x, y⟫ + -q x) = q (y - x) by
    rw [q_sub, real_inner_comm]; ring]
  exact he.integer h

def fourierPhase (x k : V) := phase (⟪x, k⟫ - q x)
def multiplier (k c : V) := phase (q c + ⟪k, c⟫)
def polarChar (b c : V) := phase (2 * ⟪b, c⟫)

/-- Both the dual Gaussian argument and the multiplier, with signs. -/
theorem shifted_index (x k c : V) :
    k + (c + c) - (x + c + (x + c)) = k - (x + x) ∧
    fourierPhase (x + c) (k + (c + c)) = fourierPhase x k * multiplier k c := by
  refine ⟨by abel, ?_⟩
  unfold fourierPhase multiplier
  rw [← phase_add, q_add]
  congr 1
  simp only [inner_add_left, inner_add_right, real_inner_comm c k,
    real_inner_self_eq_norm_sq, q]
  ring

theorem multiplier_polar (k b c : V) :
    multiplier k (b + c) = multiplier k b * multiplier k c * polarChar b c := by
  unfold multiplier polarChar
  rw [← phase_add, ← phase_add, q_add, inner_add_right]
  congr 1
  ring

theorem polar_add (b c x : V) :
    polarChar b (c + x) = polarChar b c * polarChar b x := by
  unfold polarChar
  rw [inner_add_right, mul_add, phase_add]

theorem polar_trivial (he : EvenSq (D : Set V)) (hb : b + b ∈ D) (hz : z ∈ D) :
    polarChar b z = 1 := by
  apply phase_eq_one.mpr
  rw [two_mul, ← inner_add_left]
  exact he.self_dual_subset hb _ hz

theorem multiplier_lattice (he : EvenSq (D : Set V)) (hk : Dual D k) (hz : z ∈ D) :
    multiplier k z = 1 :=
  phase_eq_one.mpr ((he.integer hz).add (hk _ hz))

theorem multiplier_lift (he : EvenSq (D : Set V)) (hk : Dual D k)
    (hc : c + c ∈ D) (hz : z ∈ D) : multiplier k (c + z) = multiplier k c := by
  rw [multiplier_polar, multiplier_lattice he hk hz, polar_trivial he hc hz, mul_one, mul_one]

theorem frequency_lift (he : EvenSq (D : Set V)) (hc : c + c ∈ D) (hz : z ∈ D) :
    multiplier (k + (z + z)) c = multiplier k c := by
  unfold multiplier
  rw [inner_add_left, ← add_assoc, phase_add]
  have h : integral ⟪z + z, c⟫ := by
    rw [inner_add_left, ← inner_add_right]
    exact he.self_dual_subset hz _ hc
  rw [phase_eq_one.mpr h, mul_one]

theorem multiplier_sign (he : EvenSq (D : Set V)) (hk : Dual D k) (hc : c + c ∈ D) :
    multiplier k c = 1 ∨ multiplier k c = -1 := by
  have h : multiplier k c ^ 2 = 1 := by
    unfold multiplier
    rw [sq, ← phase_add, phase_eq_one]
    obtain ⟨n, hn⟩ := he _ hc
    obtain ⟨m, hm⟩ := hk _ hc
    refine ⟨n + m, ?_⟩
    rw [q_double] at hn
    rw [inner_add_right] at hm
    push_cast
    linarith
  exact sq_eq_one_iff.mp h

/-- A system of lifts on a finite group, additive modulo D. -/
structure TwoLifts (D : Submodule ℤ V) (G : Type*) [AddCommGroup G] where
  rep : G → V
  dbl : ∀ c, rep c + rep c ∈ D
  add : ∀ b c, ∃ z ∈ D, rep (b + c) = rep b + rep c + z

namespace TwoLifts
variable {G : Type*} [AddCommGroup G] (T : TwoLifts D G)

def asPhase (he : EvenSq (D : Set V)) (hk : Dual D k) : QuadraticPhase G where
  f c := multiplier k (T.rep c)
  B b c := polarChar (T.rep b) (T.rep c)
  unit c := norm_phase _
  polar b c := by
    obtain ⟨z, hz, hz'⟩ := T.add b c
    have h : T.rep b + T.rep c + (T.rep b + T.rep c) ∈ D := by
      rw [add_add_add_comm]
      exact D.add_mem (T.dbl b) (T.dbl c)
    rw [hz', multiplier_lift he hk h hz, multiplier_polar]
  char b c a := by
    obtain ⟨z, hz, hz'⟩ := T.add c a
    rw [hz', polar_add, polar_trivial he (T.dbl b) hz, mul_one, polar_add]

theorem rad_iff (he : EvenSq (D : Set V)) (hk : Dual D k) (b : G) :
    (T.asPhase he hk).Rad b ↔ ∀ c, integral (2 * ⟪T.rep b, T.rep c⟫) := by
  change (∀ c, phase (2 * ⟪T.rep b, T.rep c⟫) = 1) ↔ _
  simp only [phase_eq_one]

theorem allowed_iff (he : EvenSq (D : Set V)) (hk : Dual D k) :
    (T.asPhase he hk).Allowed ↔
      ∀ b, (∀ c, integral (2 * ⟪T.rep b, T.rep c⟫)) →
        integral (q (T.rep b) + ⟪k, T.rep b⟫) := by
  unfold QuadraticPhase.Allowed
  simp only [T.rad_iff he hk]
  change (∀ b, _ → phase _ = 1) ↔ _
  simp only [phase_eq_one]

end TwoLifts
end
end Leech24
