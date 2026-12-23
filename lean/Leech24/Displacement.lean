import Leech24.Hole
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Uniform control under displacement, (C2) and (C2a)

We work in the physical coordinates after applying the deformation P.
The displacement u represents the functional prescribed by the weights.
Riesz representation produces it for every continuous linear equivalence.
In particular we do not drop the term of order two in u, nor assume an
upper cutoff on the shell of an unlisted point.
-/

namespace Leech24.Hole
open scoped RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {J I : Type*} [Fintype J] [Fintype I]
variable (A : Hole L J I)

def cost (w : J → I → ℝ) : ℝ :=
  ∑ j, (∑ i, w j i) / (Fintype.card I : ℝ)

def budget (n μ h : ℝ) : ℝ := 2 / n * (1 / μ - (n + 1) * h)

def response (w : J → I → ℝ) (x : V) : ℝ :=
  ∑ j, ∑ i, w j i * ⟪x, A.y j i⟫

/-- Subtracting a different constant on each component has no effect. -/
theorem response_sub (w : J → I → ℝ) (c : J → ℝ) (x : V) :
    A.response (fun j i => w j i - c j) x = A.response w x := by
  unfold response
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, A.balanced,
    inner_zero_right, mul_zero, sub_zero]

/-- The weighted sum in (C1) has a nonnegative correction, with the sign shown. -/
theorem response_shell (w : J → I → ℝ) (x : V) (k : ℕ) (m : J → I → ℕ)
    (hm : ∀ j i, ⟪x, A.y j i⟫ = k / (Fintype.card I : ℝ) - m j i) :
    A.response w x = k * cost w - ∑ j, ∑ i, w j i * (m j i : ℝ) := by
  unfold response cost
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [hm, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- The displaced center is P(c) + u. Here u exists independently of the
number of lattice sites under consideration. -/
theorem displacement [CompleteSpace V] (P : V ≃L[ℝ] V) (μ : ℝ) (w : J → I → ℝ) :
    ∃ u : V, ∀ x : V, 2 * ⟪P x, u⟫ = μ * A.response w x := by
  let a := ∑ j, ∑ i, (μ / 2 * w j i) • A.y j i
  let f : V →L[ℝ] ℝ := (innerSL ℝ a).comp P.symm.toContinuousLinearMap
  obtain ⟨u, hu⟩ := (InnerProductSpace.toDual ℝ V).surjective f
  refine ⟨u, fun x => ?_⟩
  have h : ⟪u, P x⟫ = ⟪a, x⟫ := by
    rw [← InnerProductSpace.toDual_apply, hu]
    change ⟪a, P.symm (P x)⟫ = _
    rw [P.symm_apply_apply]
  rw [real_inner_comm, h, real_inner_comm]
  unfold a response
  simp_rw [inner_sum, real_inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Identity (C2a), including the exact exterior defect and the norm of
the shift. The spectral remainder is written out as a difference. -/
theorem exterior_identity {n μ h ε W R : ℝ} (hn : n ≠ 0) (hμ : μ ≠ 0)
    (x y u : V) (k : ℕ) (hx : q x = 2 + 2 * k / n)
    (hu : 2 * ⟪y, u⟫ = μ * (k * W - R)) :
    q (y - u) - 2 - ε * μ =
      q u + (q y - (1 - h * μ) * q x) +
        μ * (k * (budget n μ h - W - ε) + ((k : ℝ) - 1) * (2 * h + ε) + R) := by
  rw [q_sub, hu, hx]
  unfold budget
  field_simp
  ring

theorem exterior_lower {n μ h ε W R : ℝ} (hn : n ≠ 0) (hμ : 0 < μ)
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    {x y u : V} {k : ℕ} (hk : 1 ≤ k) (hx : q x = 2 + 2 * k / n)
    (hy : (1 - h * μ) * q x ≤ q y)
    (hu : 2 * ⟪y, u⟫ = μ * (k * W - R)) :
    μ * k * (budget n μ h - W - ε) ≤ q (y - u) - 2 - ε * μ := by
  rw [exterior_identity (h := h) hn hμ.ne' x y u k hx hu]
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ μ * (((k : ℝ) - 1) * (2 * h + ε) + R) :=
    mul_nonneg hμ.le (add_nonneg
      (mul_nonneg (sub_nonneg.mpr h1) (by linarith)) hR)
  linarith [q_nonneg u]

variable [Nonempty J] [Nonempty I]

/-- All exterior shells obey one strictly positive bound uniform in the
site. The factor k gives the stronger margin of (C2a) before it is
weakened to the common bound below. -/
theorem exterior_margin (P : V ≃L[ℝ] V)
    {μ h ε : ℝ} {u : V} {w : J → I → ℝ}
    (hm : MinSq (L : Set V) 4) (he : EvenSq (L : Set V))
    (hμ : 0 < μ) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hP : ∀ x, (1 - h * μ) * q x ≤ q (P x))
    (hw : ∀ j i, 0 ≤ w j i)
    (hc : cost w < budget (Fintype.card I) μ h - ε)
    (hu : ∀ x, 2 * ⟪P x, u⟫ = μ * A.response w x)
    {x : V} (hx : A.center + x ∈ L) (hout : ∀ j i, x ≠ A.y j i) :
    0 < μ * (budget (Fintype.card I) μ h - cost w - ε) ∧
      μ * (budget (Fintype.card I) μ h - cost w - ε) ≤
        q (P x - u) - 2 - ε * μ := by
  obtain ⟨k, m, hk, hq, _, hdef⟩ := A.shell hm he hx hout
  have hR : 0 ≤ ∑ j, ∑ i, w j i * (m j i : ℝ) := by
    exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hw j i) (Nat.cast_nonneg _)))
  have hmoving := hu x
  rw [A.response_shell w x k m hdef] at hmoving
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have lower := exterior_lower hn hμ hh hε hR hk hq (hP x) hmoving
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < budget (Fintype.card I) μ h - cost w - ε := by linarith
  refine ⟨mul_pos hμ hpos, le_trans ?_ lower⟩
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hμ.le h1) hpos.le

/-- From the finite near-site inequalities and the cost bound to an
actual empty ball. The conclusion quantifies over the entire image lattice. -/
theorem empty_ball [CompleteSpace V] (P : V ≃L[ℝ] V)
    {μ h ε : ℝ} {w : J → I → ℝ}
    (hm : MinSq (L : Set V) 4) (he : EvenSq (L : Set V))
    (hμ : 0 < μ) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hP : ∀ x, (1 - h * μ) * q x ≤ q (P x))
    (hw : ∀ j i, 0 ≤ w j i)
    (hc : cost w < budget (Fintype.card I) μ h - ε)
    (hnear : ∀ j i, 2 + ε * μ + μ * A.response w (A.y j i) < q (P (A.y j i))) :
    ¬ CoversSq (P '' (L : Set V)) (2 + ε * μ) := by
  obtain ⟨u, hu⟩ := A.displacement P μ w
  intro cover
  obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := cover (P A.center + u)
  let x := z - A.center
  have hx : A.center + x ∈ L := by
    simpa [x, add_comm] using (show z ∈ L from hz)
  have hdist : q (P x - u) ≤ 2 + ε * μ := by
    rw [q_sub_comm] at hd
    have e : P x - u = P z - (P A.center + u) := by
      rw [show x = z - A.center from rfl, map_sub]
      abel
    rw [e]
    exact hd
  by_cases h : ∃ j i, x = A.y j i
  · obtain ⟨j, i, hij⟩ := h
    rw [hij, q_sub, hu] at hdist
    linarith [q_nonneg u, hnear j i]
  · have ho : ∀ j i, x ≠ A.y j i := fun j i e => h ⟨j, i, e⟩
    obtain ⟨hp, hb⟩ := A.exterior_margin P hm he hμ hh hε hP hw hc hu hx ho
    linarith

end
end Leech24.Hole
