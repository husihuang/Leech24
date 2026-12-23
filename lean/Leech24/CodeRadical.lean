import Leech24.Puncture
import Leech24.LayerSeparation
import Leech24.Index

/-!
# Identifying the analytic radical with binary self-orthogonality
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {G : Type*} [AddCommGroup G] {N : Submodule ℤ Space}

theorem half_pair (c d : Word) (z w : ZVec) :
    2 * ⟪half c + iv z,half d + iv w⟫ =
    (meet c d:ℝ)/2 + ((dot (bits c) w + dot z (bits d) + 2*dot z w:ℤ):ℝ) := by
  unfold half meet
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,iv_inner]
  push_cast
  ring

theorem half_pair_iff (c d : Word) (z w : ZVec) :
    integral (2 * ⟪half c + iv z,half d + iv w⟫) ↔ 2 ∣ meet c d := by
  rw [half_pair]
  generalize dot (bits c) w + dot z (bits d) + 2*dot z w = b
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a-b,?_⟩
    have he : (meet c d:ℝ) = 2*((a:ℝ)-b) := by linarith
    exact_mod_cast he
  · rintro ⟨a,ha⟩
    refine ⟨a+b,?_⟩
    rw [ha]
    push_cast
    ring

variable (hN : ExactGrid N) (p : Projection grid N G)

theorem ExactGrid.representation (c : code N) :
    ∃ z, p.lifts.rep (hN.toTwo p c) = half c.val + iv z :=
  (hN.proj_iff p (x := p.sectionMap (p.π (lifted c))) (c := c)).mp (p.project_section _)

theorem ExactGrid.pairing (c d : code N) :
    integral (2*⟪p.lifts.rep (hN.toTwo p c),p.lifts.rep (hN.toTwo p d)⟫) ↔
    2 ∣ meet c.val d.val := by
  obtain ⟨v,hv⟩ := hN.representation p c
  obtain ⟨w,hw⟩ := hN.representation p d
  rw [hv,hw,half_pair_iff]

variable [Fintype (twoPart G)]

theorem ExactGrid.radical_iff (c : code N) :
    hN.toTwo p c ∈ p.lifts.radical ↔ ∀ d ∈ code N, 2 ∣ meet c.val d := by
  simp only [TwoLifts.radical,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h d hd => (hN.pairing p c ⟨d,hd⟩).mp (h _)
  · intro h x
    obtain ⟨d,rfl⟩ := hN.toTwo_surj p x
    exact (hN.pairing p c d).mpr (h _ d.property)

include hN in
theorem ExactGrid.self_orth (he : p.lifts.radical.card = Fintype.card (twoPart G)) :
    SelfOrth N := by
  have hh := Finset.eq_univ_of_card p.lifts.radical he
  intro c hc
  exact (hN.radical_iff p ⟨c,hc⟩).mp (by rw [hh]; exact Finset.mem_univ _)

include hN p in
theorem ExactGrid.d_bound (hd : DistanceEight N) {d : ℕ}
    (he : Fintype.card (twoPart G) = 2^d) : d ≤ 12 := by
  have hh := code_size hd
  rw [hN.code_card p,Nat.card_eq_fintype_card,he] at hh
  by_contra! huv
  have hl := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 13 ≤ d by omega)
  omega

end
end Leech24.Frame
