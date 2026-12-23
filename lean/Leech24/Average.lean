import Leech24.Phase
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Averaging an absolutely convergent shifted sum

All series are expressed using HasSum. In particular a nonconvergent
series cannot contribute through the default value of tsum. The index
type is X × D*, where X parametrizes the classes in N/D. For each
two-torsion class we explicitly construct the permutation, including
the change of representative in X.
-/
namespace Leech24
noncomputable section
open scoped RealInnerProductSpace

variable {G X Y : Type*}

section Arbitrary
variable [Fintype G] [Nonempty G]
/-- Finite averaging over an arbitrary family of permutations of the
index type of a series. No choice of order of summation is required. -/
theorem average_permutations {g : Y → ℂ} {s : ℂ} (h : HasSum g s)
    (σ : G → Y ≃ Y) (χ : Y → G → ℂ)
    (ht : ∀ c u, g (σ c u) = g u * χ u c) :
    HasSum (fun u => g u * ((∑ c, χ u c) / (Fintype.card G : ℂ))) s := by
  have hi (c : G) (_ : c ∈ Finset.univ) : HasSum (fun u => g u * χ u c) s :=
    ((σ c).hasSum_iff.mpr h).congr_fun fun u => (ht c u).symm
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := (hasSum_sum (a := fun _ => s) hi).div_const (Fintype.card G : ℂ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc] at hh
  exact hh.congr_fun fun u => by rw [← Finset.mul_sum, mul_div_assoc]

end Arbitrary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {D : Submodule ℤ V} [AddCommGroup G] [AddCommGroup X]
variable {T : TwoLifts D G}

abbrev Frequencies (D : Submodule ℤ V) := {k : V // Dual D k}

/-- Representatives of X = N/D compatible with addition by the chosen
lifts on G. Injectivity and surjectivity are not needed for averaging. -/
structure Representatives (T : TwoLifts D G) (X : Type*) [AddCommGroup X] where
  rep : X → V
  inc : G → X
  compat : ∀ c x, ∃ z ∈ D, rep (x + inc c) = rep x + (T.rep c + z)

namespace Representatives
variable (R : Representatives T X) (he : EvenSq (D : Set V))

def delta (c : G) (x : X) := R.rep (x + R.inc c) - R.rep x

omit [InnerProductSpace ℝ V] in
theorem lift (c : G) (x : X) : ∃ z ∈ D, R.delta c x = T.rep c + z := by
  obtain ⟨z, hz, hh⟩ := R.compat c x
  exact ⟨z, hz, by rw [delta, hh, add_sub_cancel_left]⟩

omit [InnerProductSpace ℝ V] in
theorem add_delta (c : G) (x : X) : R.rep (x + R.inc c) = R.rep x + R.delta c x := by
  unfold delta
  abel

omit [InnerProductSpace ℝ V] in
theorem double_mem (c : G) (x : X) : R.delta c x + R.delta c x ∈ D := by
  obtain ⟨z, hz, hh⟩ := R.lift c x
  rw [hh, add_add_add_comm]
  exact D.add_mem (T.dbl c) (D.add_mem hz hz)

def translate (c : G) : X × Frequencies D ≃ X × Frequencies D where
  toFun u := (u.1 + R.inc c,
    ⟨u.2.val + (R.delta c u.1 + R.delta c u.1),
      u.2.property.add (he.self_dual_subset (R.double_mem c u.1))⟩)
  invFun u := (u.1 - R.inc c,
    ⟨u.2.val - (R.delta c (u.1 - R.inc c) + R.delta c (u.1 - R.inc c)),
      u.2.property.sub (he.self_dual_subset (R.double_mem c (u.1 - R.inc c)))⟩)
  left_inv u := by
    refine Prod.ext (add_sub_cancel_right _ _) (Subtype.ext ?_)
    simp
  right_inv u := by
    refine Prod.ext (sub_add_cancel _ _) (Subtype.ext ?_)
    simp

def argument (u : X × Frequencies D) := u.2.val - (R.rep u.1 + R.rep u.1)
def term (w : V → ℂ) (u : X × Frequencies D) :=
  fourierPhase (R.rep u.1) u.2.val * w (R.argument u)

theorem term_shift (w : V → ℂ) (c : G) (u : X × Frequencies D) :
    R.term w (R.translate he c u) = R.term w u * multiplier u.2.val (T.rep c) := by
  obtain ⟨z, hz, hl⟩ := R.lift c u.1
  have hm : multiplier u.2.val (R.delta c u.1) = multiplier u.2.val (T.rep c) := by
    rw [hl, multiplier_lift he u.2.property (T.dbl c) hz]
  unfold term argument
  change fourierPhase (R.rep (u.1 + R.inc c)) (u.2.val + (R.delta c u.1 + R.delta c u.1)) *
    w (u.2.val + (R.delta c u.1 + R.delta c u.1) -
      (R.rep (u.1 + R.inc c) + R.rep (u.1 + R.inc c))) = _
  rw [R.add_delta c u.1, (shifted_index _ _ _).1, (shifted_index _ _ _).2, hm]
  ring

variable [Fintype G]

theorem averaged {w : V → ℂ} {s : ℂ} (hs : HasSum (R.term w) s) :
    HasSum (fun u => R.term w u * (T.asPhase he u.2.property).avg) s :=
  average_permutations hs (R.translate he) (fun u c => multiplier u.2.val (T.rep c))
    (R.term_shift he w)

def allowed (T : TwoLifts D G) (k : V) :=
  ∀ b, (∀ c, integral (2 * ⟪T.rep b, T.rep c⟫)) → integral (q (T.rep b) + ⟪k, T.rep b⟫)

open scoped Classical in
def selected (w : V → ℂ) (u : X × Frequencies D) : ℝ :=
  if allowed T u.2.val then ‖w (R.argument u)‖ else 0

/-- The phase average gives its exact factor before any absolute values
are taken. The series on the right is restricted to allowed frequencies. -/
theorem bound {w : V → ℂ} {s : ℂ} {r : ℝ} {l : ℕ} (hs : HasSum (R.term w) s)
    (hr : HasSum (R.selected w) r)
    (hc : ∀ k : Frequencies D,
      Fintype.card G = (T.asPhase he k.property).radical.card * 2 ^ (2 * l)) :
    ‖s‖ ≤ r * (1 / (2 : ℝ) ^ l) := by
  classical
  refine (R.averaged he hs).norm_le_of_bounded (hr.mul_right _) ?_
  intro u
  rw [norm_mul]
  unfold selected
  by_cases h : allowed T u.2.val
  · rw [if_pos h, (T.asPhase he u.2.property).norm_avg
      ((T.allowed_iff he u.2.property).mpr h) (hc u.2)]
    simp [term, fourierPhase]
  · have hh := mt (T.allowed_iff he u.2.property).mp h
    rw [if_neg h, (T.asPhase he u.2.property).avg_zero hh]
    simp

end Representatives

namespace TwoLifts
variable (T : TwoLifts D G)

def gamma : Set V := {x | ∃ b, (∀ c, integral (2 * ⟪T.rep b, T.rep c⟫)) ∧
  ∃ z ∈ D, x = T.rep b + z}

/-- If no frequency is allowed the series is zero. Otherwise any one
solution k₀ identifies the full set of solutions inside D* as the coset
of the dual of Γ. In particular the estimate does not require an
extension of a mod-two functional to prove that a solution exists. -/
theorem coset_iff {k k₀ : V} (hk : Dual D k) (h₀ : Dual D k₀)
    (ha : Representatives.allowed T k₀) :
    Representatives.allowed T k ↔ ∀ u ∈ T.gamma, integral ⟪k - k₀, u⟫ := by
  constructor
  · intro h u hu
    obtain ⟨b, hb, z, hz, rfl⟩ := hu
    rw [inner_add_right]
    refine integral.add ?_ ((hk.sub h₀) _ hz)
    rw [inner_sub_left]
    simpa only [add_sub_add_left_eq_sub] using (h b hb).sub (ha b hb)
  · intro h b hb
    have ht : T.rep b ∈ T.gamma := ⟨b, hb, 0, D.zero_mem, (add_zero _).symm⟩
    have hw := (ha b hb).add (h _ ht)
    rw [inner_sub_left, add_assoc, add_sub_cancel] at hw
    exact hw

end TwoLifts
end
end Leech24
