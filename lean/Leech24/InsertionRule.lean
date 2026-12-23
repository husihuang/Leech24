import Leech24.ShellParts

/-!
# A calculus for homogeneous polynomial tests on the minimal shell
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}

variable {p q₁ : Space → ℝ} {m : ℕ}

theorem IP.congr {u h : Space → ℝ} (hi : IP w A n f g) (hf : ∀ x, f x = u x) (hg : ∀ x, g x = h x) :
    IP w A n u h := by rw [← funext hf,← funext hg]; exact hi

theorem IP.sum {ι : Type*} (s : Finset ι) {f g : ι → Space → ℝ}
    (h : ∀ i ∈ s, IP w A n (f i) (g i)) :
    IP w A n (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  intro v
  have he (x) :
      defect w A n (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) v x =
        ∑ i ∈ s, defect w A n (f i) (g i) v x := by
    simp only [defect,sub_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [avg_congr he,avg_sum s (fun i => defect w A n (f i) (g i) v)]
  exact Finset.sum_eq_zero fun i hi => h i hi v

def Rule (w : Space) (n : ℕ) (f g : Space → ℝ) :=
  ∀ ⦃A : ℝ⦄ ⦃m : ℕ⦄ ⦃p q₁ : Space → ℝ⦄, IP w A (m+n) p q₁ →
    IP w A m (fun x => p x * f x) (fun x => q₁ x * f x + p x * g x)

theorem Rule.congr {u h : Space → ℝ} (hi : Rule w n f g)
    (hf : ∀ x, f x = u x) (hg : ∀ x, g x = h x) :
    Rule w n u h := by rw [← funext hf,← funext hg]; exact hi

theorem Rule.sum {ι : Type*} (s : Finset ι) {f g : ι → Space → ℝ}
    (h : ∀ i ∈ s, Rule w n (f i) (g i)) :
    Rule w n (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  intro A m p q₁ he
  refine (IP.sum s (f := fun i x => p x * f i x) (g := fun i x => q₁ x * f i x + p x * g i x)
    (fun i hi => h i hi he)).congr ?_ ?_
  · exact fun x => (Finset.mul_sum _ _ _).symm
  · intro x; simp only [Finset.mul_sum,Finset.sum_add_distrib]

theorem Rule.mul (hf : Rule w n f g) (hp : Rule w m p q₁) :
    Rule w (n+m) (fun x => f x * p x) (fun x => g x * p x + f x * q₁ x) := by
  intro A k r s h
  rw [Nat.add_comm n m,← Nat.add_assoc] at h
  exact (hp (hf h)).congr (fun x => by ring) (fun x => by ring)

theorem linear_rule (w a : Space) : Rule w 1 (fun x => ⟪x,a⟫) (fun _ => ⟪w,a⟫) :=
  fun ⦃_⦄ ⦃_⦄ ⦃_ _⦄ h => h.insert a

theorem Rule.pow (hf : Rule w n f g) (k : ℕ) :
    Rule w (n*k) (fun x => f x^k) (fun x => (k:ℝ) * f x^(k-1) * g x) := by
  induction k with
  | zero =>
    intro A m p q₁ h
    simpa using h
  | succ k ih =>
    rw [Nat.mul_succ]
    refine (ih.mul hf).congr (fun x => pow_succ _ _ |>.symm) fun x => ?_
    cases k <;> simp only [Nat.succ_sub_one,Nat.cast_succ] <;> ring

theorem Rule.evaluate (h : Rule w (2*k+1) f g) (hk : k ≤ 4) :
    (2*(k:ℝ)+24) * avg (fun x => ⟪x,w⟫*f x) = avg g := by
  have he := h (m := 0) (by rw [Nat.zero_add]; exact initial w k hk :
    IP w (2*(k:ℝ)+24) (0+(2*k+1)) (fun _ => 1) (fun _ => 0))
  simpa using he.final

end
end Leech24.Rigidity
