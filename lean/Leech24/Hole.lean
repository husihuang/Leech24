import Leech24.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every exterior shell of a balanced hole (C.2)

The argument does not enumerate sites. Balanced lists of vectors of norm
squared two in any real inner product space are enough. We derive the
integer decomposition for every unlisted point, not just points lying
near the first shell.
-/

namespace Leech24
open scoped RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {J I : Type*} [Fintype I]

/-- The centering and spanning facts from the cycle Gram matrices.
No completeness assumption about the list of nearest points is made. -/
structure Hole (L : Submodule ℤ V) (J I : Type*) [Fintype I] where
  center : V
  y : J → I → V
  site : ∀ j i, center + y j i ∈ L
  radius : ∀ j i, q (y j i) = 2
  balanced : ∀ j, ∑ i, y j i = 0
  total : ∀ x, (∀ j i, ⟪x, y j i⟫ = 0) → x = 0

namespace Hole

variable (A : Hole L J I)

theorem defect {x : V} (hm : MinSq (L : Set V) 4) (hev : EvenSq (L : Set V))
    (hx : A.center + x ∈ L) (hout : ∀ j i, x ≠ A.y j i) (j : J) (i : I) :
    ∃ m : ℕ, ⟪x, A.y j i⟫ = (q x - 2) / 2 - m := by
  have hv : x - A.y j i ∈ L := by
    simpa only [add_sub_add_left_eq_sub] using L.sub_mem hx (A.site j i)
  have hl := hm _ hv (sub_ne_zero.mpr (hout j i))
  obtain ⟨z, hz⟩ := hev _ hv
  have h2 : (2 : ℝ) ≤ z := by linarith
  have h3 : 0 ≤ z - 2 := sub_nonneg.mpr (by exact_mod_cast h2)
  refine ⟨(z - 2).toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h3, Int.cast_sub, Int.cast_ofNat]
  linarith [q_sub x (A.y j i), A.radius j i]

variable [Nonempty J] [Nonempty I]

/-- The common shell index and nonnegative integer vectors in (C1).
In particular no extra point at squared distance two can occur. -/
theorem shell {x : V} (hm : MinSq (L : Set V) 4) (hev : EvenSq (L : Set V))
    (hx : A.center + x ∈ L) (hout : ∀ j i, x ≠ A.y j i) :
    ∃ (k : ℕ) (m : J → I → ℕ), 1 ≤ k ∧
      q x = 2 + 2 * k / (Fintype.card I : ℝ) ∧
      (∀ j, ∑ i, m j i = k) ∧
      ∀ j i, ⟪x, A.y j i⟫ = k / (Fintype.card I : ℝ) - m j i := by
  classical
  choose m hm' using A.defect hm hev hx hout
  have totals (j : J) :
      ((∑ i, m j i : ℕ) : ℝ) = (Fintype.card I : ℝ) * ((q x - 2) / 2) := by
    have h0 : (∑ i, ⟪x, A.y j i⟫) = 0 := by
      rw [← inner_sum, A.balanced, inner_zero_right]
    simp_rw [hm'] at h0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
    rw [Nat.cast_sum]
    linarith
  let j₀ : J := Classical.arbitrary J
  let k := ∑ i, m j₀ i
  have hs (j : J) : ∑ i, m j i = k := by
    exact_mod_cast (totals j).trans (totals j₀).symm
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have ha : (q x - 2) / 2 = (k : ℝ) / Fintype.card I := by
    apply (eq_div_iff hn).mpr
    rw [mul_comm]
    exact (totals j₀).symm
  have hq : q x = 2 + 2 * k / (Fintype.card I : ℝ) := by
    rw [mul_div_assoc]
    linarith
  refine ⟨k, m, ?_, hq, hs, fun j i => by rw [hm', ha]⟩
  by_contra h
  have hk : k = 0 := by omega
  have hzero : x = 0 := by
    apply A.total
    intro j i
    have hle : m j i ≤ ∑ a, m j a :=
      Finset.single_le_sum (f := m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hz : m j i = 0 := Nat.eq_zero_of_le_zero (hle.trans_eq ((hs j).trans hk))
    rw [hm', ha, hk, hz]
    simp
  rw [hzero, q_zero, hk] at hq
  norm_num at hq

theorem nearest_iff {x : V} (hm : MinSq (L : Set V) 4) (hev : EvenSq (L : Set V))
    (hx : A.center + x ∈ L) : q x ≤ 2 ↔ ∃ j i, x = A.y j i := by
  constructor
  · intro hx2
    by_contra h
    have hn : ∀ j i, x ≠ A.y j i := fun j i e => h ⟨j,i,e⟩
    obtain ⟨k, _, hk, hq, _, _⟩ := A.shell hm hev hx hn
    have hk' : 0 < k := hk
    have hi : 0 < Fintype.card I := Fintype.card_pos
    have : 0 < 2 * k / (Fintype.card I : ℝ) := by positivity
    linarith
  · rintro ⟨j,i,rfl⟩
    exact (A.radius j i).le

end Hole
end
end Leech24
