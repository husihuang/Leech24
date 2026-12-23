import Leech24.Torsion
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Why d + ℓ is even

This avoids a symplectic basis argument. Shift the sign function by
an arbitrary character of the two-torsion. Some Fourier coefficient
is nonzero, so its integral square is exactly |G|·|radical|. Taking
the exponent at 2 proves parity.
-/
namespace Leech24
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem exists_nonzero_transform (f : G → ℂ) (hf : f 0 ≠ 0) :
    ∃ ψ : AddChar G ℂ, (∑ b, f b * ψ b) ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  have hz : ∑ ψ : AddChar G ℂ, ∑ b, f b * ψ b = 0 := Finset.sum_eq_zero fun _ _ => h _
  rw [Finset.sum_comm] at hz
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, mul_ite, mul_zero] at hz
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hf, hc] at hz

omit [Fintype G] in
theorem binary_char (h2 : ∀ b : G, b + b = 0) (ψ : AddChar G ℂ) (b : G) :
    ψ b = 1 ∨ ψ b = -1 :=
  sq_eq_one_iff.mp (by rw [sq, ← ψ.map_add_eq_mul, h2, ψ.map_zero_eq_one])

omit [AddCommGroup G] in
theorem integral_sum_of_signs (f : G → ℂ) (h : ∀ b, f b = 1 ∨ f b = -1) :
    ∃ n : ℕ, ‖∑ b, f b‖ = n := by
  have he (b : G) : ∃ k : ℤ, f b = k := by
    rcases h b with ha | ha
    · exact ⟨1, by simpa using ha⟩
    · exact ⟨-1, by simpa using ha⟩
  choose k hk using he
  refine ⟨(∑ b, k b).natAbs, ?_⟩
  simp_rw [hk, ← Int.cast_sum, Complex.norm_intCast]
  simp

namespace QuadraticPhase
variable (Q : QuadraticPhase G)

def twist (h2 : ∀ c : G, c + c = 0) (ψ : AddChar G ℂ) : QuadraticPhase G where
  f c := Q.f c * ψ c
  B := Q.B
  unit c := by
    rw [norm_mul, Q.unit]
    rcases binary_char h2 ψ c with h | h <;> simp [h]
  polar b c := by
    rw [Q.polar, ψ.map_add_eq_mul]
    ring
  char := Q.char

theorem card_product_square (h2 : ∀ c : G, c + c = 0)
    (hs : ∀ b, Q.f b = 1 ∨ Q.f b = -1) :
    ∃ n : ℕ, Fintype.card G * Q.radical.card = n ^ 2 := by
  classical
  have hn : Q.f 0 ≠ 0 := norm_pos_iff.mp (by rw [Q.unit]; exact zero_lt_one)
  obtain ⟨ψ, hp⟩ := exists_nonzero_transform Q.f hn
  let Q' := Q.twist h2 ψ
  have hh : Q'.Allowed := by
    by_contra h
    have hz := Q'.avg_zero h
    have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact hp ((div_eq_zero_iff.mp hz).resolve_right hc)
  have hsign (c : G) : Q'.f c = 1 ∨ Q'.f c = -1 := by
    change Q.f c * ψ c = 1 ∨ Q.f c * ψ c = -1
    rcases hs c with h | h <;> rcases binary_char h2 ψ c with e | e <;> simp [h, e]
  obtain ⟨n, hn'⟩ := integral_sum_of_signs Q'.f hsign
  have he : ∑ b ∈ Q'.radical, Q'.f b = (Q'.radical.card : ℂ) := by
    rw [Finset.sum_congr rfl (fun b hb => hh b ((Q'.mem_radical b).mp hb))]
    simp
  have ha := Q'.square
  rw [he, hn', Complex.ofReal_pow, Complex.ofReal_natCast] at ha
  refine ⟨n, ?_⟩
  have heq : Q'.radical = Q.radical := rfl
  rw [heq] at ha
  exact_mod_cast ha.symm

end QuadraticPhase

theorem exponent_even {k n : ℕ} (h : 2 ^ k = n ^ 2) : k % 2 = 0 := by
  have he := congrArg (fun x : ℕ => x.factorization 2) h
  change (2 ^ k).factorization 2 = (n ^ 2).factorization 2 at he
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at he
  omega

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {D : Submodule ℤ V} {T : TwoLifts D G}

theorem TwoLifts.exponent_even (he : EvenSq (D : Set V)) (h2 : ∀ b : G, b + b = 0)
    {d ℓ : ℕ} (hd : Fintype.card G = 2 ^ d) (hℓ : T.radical.card = 2 ^ ℓ) :
    (d + ℓ) % 2 = 0 := by
  have h0 : Dual D (0 : V) := fun _ _ => ⟨0, by simp⟩
  obtain ⟨n, hn⟩ := (T.asPhase he h0).card_product_square h2
    (fun c => multiplier_sign he h0 (T.dbl c))
  rw [T.radical_eq, hd, hℓ, ← pow_add] at hn
  exact Leech24.exponent_even hn

end
end Leech24
