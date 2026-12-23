import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The finite Gauss average in (22)

All sums use the counting measure. We work with actual complex values,
including conjugation. The characters need not be presented by coordinates.
The result is valid for any finite abelian group. In the application the
group is the two-torsion of N/D and B is the binary polar character.
-/
namespace Leech24

open scoped ComplexConjugate
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sum_shift (g : G → ℂ) (a : G) : (∑ b, g (b + a)) = ∑ b, g b :=
  Equiv.sum_comp (Equiv.addRight a) g

/-- Cancellation by translation, without a division by the value of g. -/
theorem sum_shift_zero (g : G → ℂ) (a : G) {v : ℂ} (hn : v ≠ 1)
    (h : ∀ b, g (b + a) = v * g b) : ∑ b, g b = 0 := by
  have he := sum_shift g a
  simp_rw [h, ← Finset.mul_sum] at he
  exact (mul_eq_zero.mp (show (v - 1) * ∑ b, g b = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem character_zero (g : G → ℂ) (h : ∀ a b, g (a + b) = g a * g b)
    (hne : ¬ ∀ b, g b = 1) : ∑ b, g b = 0 := by
  obtain ⟨a, ha⟩ := not_forall.mp hne
  exact sum_shift_zero g a ha fun b => by rw [add_comm, h]

/-- Orthogonality including the trivial character, for the second sum over N/D. -/
theorem character_sum (g : G → ℂ) (h : ∀ a b, g (a + b) = g a * g b)
    [Decidable (∀ a, g a = 1)] :
    ∑ b, g b = if ∀ b, g b = 1 then (Fintype.card G : ℂ) else 0 := by
  split
  · next h => simp [h]
  · next hn => exact character_zero g h hn

structure QuadraticPhase (G : Type*) [AddCommGroup G] where
  f : G → ℂ
  B : G → G → ℂ
  unit : ∀ c, ‖f c‖ = 1
  polar : ∀ b c, f (b + c) = f b * f c * B b c
  char : ∀ b c a, B b (c + a) = B b c * B b a

namespace QuadraticPhase
variable (Q : QuadraticPhase G)

def Rad (b : G) : Prop := ∀ c, Q.B b c = 1

def radical : Finset G := by
  classical
  exact Finset.univ.filter Q.Rad

@[simp] theorem mem_radical (b : G) : b ∈ Q.radical ↔ Q.Rad b := by
  classical
  simp [radical]

def avg : ℂ := (∑ b, Q.f b) / (Fintype.card G : ℂ)

def Allowed : Prop := ∀ b, Q.Rad b → Q.f b = 1

omit [Fintype G] in
theorem correlate (b c : G) :
    Q.f (b + c) * conj (Q.f c) = Q.f b * Q.B b c := by
  rw [Q.polar]
  calc
    _ = Q.f b * Q.B b c * (Q.f c * conj (Q.f c)) := by ring
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Q.unit]; simp

/-- First average, then take the modulus. -/
theorem square :
    ((‖∑ b, Q.f b‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card G : ℂ) * ∑ b ∈ Q.radical, Q.f b := by
  classical
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.mul_sum]
  calc
    _ = ∑ c, ∑ b, Q.f (b + c) * conj (Q.f c) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_mul, sum_shift]
    _ = ∑ b, Q.f b * ∑ c, Q.B b c := by
      rw [Finset.sum_comm]
      simp_rw [Q.correlate, Finset.mul_sum]
    _ = _ := by
      unfold radical
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : Q.Rad b
      · rw [if_pos hb, mul_comm]
        simp [show ∀ c, Q.B b c = 1 from hb]
      · rw [if_neg hb, character_zero (Q.B b) (Q.char b) hb, mul_zero, mul_zero]

theorem avg_zero (h : ¬ Q.Allowed) : Q.avg = 0 := by
  unfold Allowed at h
  push_neg at h
  obtain ⟨a, ha, hn⟩ := h
  have hz : (∑ b, Q.f b) = 0 := by
    apply sum_shift_zero Q.f a hn
    intro b
    rw [add_comm, Q.polar, ha b, mul_one]
  rw [avg, hz, zero_div]

theorem norm_avg_sq (h : Q.Allowed) :
    ‖Q.avg‖ ^ 2 = (Q.radical.card : ℝ) / Fintype.card G := by
  have he : ∑ b ∈ Q.radical, Q.f b = (Q.radical.card : ℂ) := by
    rw [Finset.sum_congr rfl (fun b hb => h b ((Q.mem_radical b).mp hb))]
    simp
  have ht : ‖∑ b, Q.f b‖ ^ 2 = (Fintype.card G : ℝ) * Q.radical.card := by
    apply Complex.ofReal_injective
    rw [Q.square, he]
    push_cast
    rfl
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, norm_div, div_pow, ht, Complex.norm_natCast]
  field_simp

theorem avg_dichotomy [Decidable Q.Allowed] :
    ‖Q.avg‖ ^ 2 = if Q.Allowed then (Q.radical.card : ℝ) / Fintype.card G else 0 := by
  split
  · next h => exact Q.norm_avg_sq h
  · next h => simp [Q.avg_zero h]

/-- For d - ℓ = 2s the square root is exactly 1 / 2^s. -/
theorem norm_avg {s : ℕ} (h : Q.Allowed)
    (hcard : Fintype.card G = Q.radical.card * 2 ^ (2 * s)) :
    ‖Q.avg‖ = 1 / (2 : ℝ) ^ s := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Q.norm_avg_sq h]
  field_simp
  rw [hcard]
  push_cast
  ring

end QuadraticPhase
end
end Leech24
