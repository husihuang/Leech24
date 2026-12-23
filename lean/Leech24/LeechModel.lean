import Leech24.CodeCounts

/-!
# The normalized coordinate model and the exact change of scale in (D2)
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real

def leechNum (b : ℤ) (c : Word) (z : ZVec) : ZVec :=
  (b • bits 1 + (2:ℤ) • bits c) + (4:ℤ) • z

def leechPoint (b : ℤ) (c : Word) (z : ZVec) :=
  (√8)⁻¹ • iv (leechNum b c z)

def Leech (C : Submodule (ZMod 2) Word) : Set Space :=
  {x | ∃ (c : Word) (b : ℤ) (z : ZVec), c ∈ C ∧ (b = 0 ∨ b = 1) ∧
    2 ∣ tot z - b ∧ x = leechPoint b c z}

theorem leechNum_at (b : ℤ) (c : Word) (z : ZVec) (i : Ax) :
    leechNum b c z i = 4*z i + 2*bits c i + b := by
  simp [leechNum]; ring

theorem sqrt_scale : √2 * √8 = 4 := by
  rw [← Real.sqrt_mul (by norm_num),show (2:ℝ)*8 = 4^2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem leechPoint_eq (b : ℤ) (c : Word) (z : ZVec) :
    leechPoint b c z = √2 • ((b:ℝ) • quarter 0 + half c + iv z) := by
  have he : (√8)⁻¹ = √2/4 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_div_assoc,mul_comm,sqrt_scale]; norm_num
  ext i
  simp only [leechPoint,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,iv_at,leechNum_at,
    quarter_at,bits_zero,Pi.zero_apply,half,he]
  push_cast
  ring

theorem scale_inj : Function.Injective (fun x : Space => √2 • x) :=
  smul_right_injective Space (by positivity : √2 ≠ 0)

theorem model_iff (C : Submodule (ZMod 2) Word) (x : Space) :
    x ∈ Model C ↔ √2 • x ∈ Leech C := by
  constructor
  · rintro (⟨c,hc,z,hz,rfl⟩|⟨c,hc,z,hz,rfl⟩)
    · exact ⟨c,0,z,hc,Or.inl rfl,by simpa using hz,by simp [leechPoint_eq]⟩
    · rw [Int.odd_iff] at hz
      exact ⟨c,1,z,hc,Or.inr rfl,by omega,by simp [leechPoint_eq]⟩
  · rintro ⟨c,b,z,hc,hb,hz,hx⟩
    rw [leechPoint_eq] at hx
    have he := scale_inj hx
    rcases hb with rfl|rfl
    · exact Or.inl ⟨c,hc,z,by simpa using hz,by simpa using he⟩
    · exact Or.inr ⟨c,hc,z,by rw [Int.odd_iff]; omega,by simpa using he⟩

theorem leech_norm_num (b : ℤ) (c : Word) (z : ZVec) :
    8*q (leechPoint b c z) = (normNum (leechNum b c z):ℝ) := by
  rw [leechPoint,q_smul,iv_norm,inv_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem equation_D2 {G : Type*} [AddCommGroup G] {N : Submodule ℤ Space}
    (p : Projection grid N G) (hn : Nat.card G = 8192) (hN : ExactGrid N)
    (hd : DistanceEight N) (h₄ : Doubles N) (h₈ : NoEight N) (h : NoNearest N) :
    GoodCode N ∧ ∃ d, ∀ x, x ∈ N ↔ √2 • signIso d x ∈ Leech (code N) := by
  obtain ⟨d,he⟩ := dyadic_model p hn hN hd h₄ h₈ h
  exact ⟨recover_code p hn hN hd h₄ h₈ h,d,fun x => (he x).trans (model_iff _ _)⟩

end
end Leech24.Frame
