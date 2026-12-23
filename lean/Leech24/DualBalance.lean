import Leech24.Heights
import Leech24.Balance
import Leech24.Phase

/-!
# The obstruction at height three

We split at the rational number 1.5086. Both strict inequalities
can then be checked using only rational arithmetic.
-/
namespace Leech24
noncomputable section
open Module Voronoi
open scoped RealInnerProductSpace Classical

theorem sum_distinguished {X : Type*} (s : Finset X) {a : X} (ha : a ∈ s)
    (f : X → ℝ) {c b : ℝ} (hc : c ≤ f a) (hb : ∀ x ∈ s, b ≤ f x) :
    c + ((s.card : ℝ) - 1) * b ≤ ∑ x ∈ s, f x := by
  have hh := Finset.sum_le_sum (s := s.erase a) (fun x hx => hb x (Finset.mem_of_mem_erase hx))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha,
    Nat.cast_sub (Finset.card_pos.mpr ⟨a, ha⟩), Nat.cast_one] at hh
  rw [← Finset.add_sum_erase s f ha]
  exact add_le_add hc hh

namespace Dual
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {w p y x : V}

theorem integer_gap {t : ℝ} (h : integral t) : t ≤ 1 ∨ 2 ≤ t := by
  obtain ⟨n,rfl⟩ := h
  exact_mod_cast (by omega : n ≤ 1 ∨ 2 ≤ n)

theorem forced_side (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2)
    (hp : p ∈ cell L) {S : Set V} (hf : S.Finite) (hs : S ⊆ active L p) (hx : x ∈ S)
    {n : ℕ} (hn : n ≤ S.ncard) (y : V) {c b : ℝ} (hc0 : 0 ≤ c) (hb0 : 0 ≤ b)
    (hx' : c ≤ ⟪y,x-p⟫) (hall : ∀ v ∈ S, b ≤ ⟪y,v-p⟫) :
    c^2 + ((n : ℝ)-1)*b^2 ≤ 2*q y := by
  let s := hf.toFinset
  have hmem (v : V) : v ∈ s ↔ v ∈ S := Set.Finite.mem_toFinset _
  rw [Set.ncard_eq_toFinset_card _ hf] at hn
  have h₁ := sum_distinguished s ((hmem _).mpr hx) (fun v => ⟪y,v-p⟫^2)
    (pow_le_pow_left₀ hc0 hx' 2) (fun v hv => pow_le_pow_left₀ hb0 (hall v ((hmem _).mp hv)) 2)
  have h₂ := heights_one_side hm (by norm_num : (0 : ℝ) ≤ 2) le_rfl s p y
    (fun v hv => by
      obtain ⟨ha, he⟩ := active_iff.mp (hs ((hmem _).mp hv))
      exact ⟨ha, he.trans_le (cell_bound hc hp)⟩)
    (fun v hv => hb0.trans (hall v ((hmem _).mp hv)))
  have hnum : (n : ℝ) ≤ s.card := by exact_mod_cast hn
  have hle := mul_le_mul_of_nonneg_right (sub_le_sub_right hnum 1) (sq_nonneg b)
  linarith

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem height_three (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hy : Dual L y) (hw : w ∈ L) (hq : q w ≤ 8)
    (hh : ⟪y,w⟫ = 3) : 2.56 < q y := by
  let B (v : V) := ⟪y,v⟫ ≤ 1
  have hB (v : V) (hv : v ∈ L) : B (w-v) ↔ ¬ B v := by
    unfold B
    rw [inner_sub_right, hh]
    constructor
    · intro h
      linarith
    · intro h
      linarith [(integer_gap (hy _ hv)).resolve_left h]
  obtain ⟨p, hp, hl, hh'⟩ := balanced hd hm hc hw hq B hB
  rcases le_total (1.5086 : ℝ) ⟪y,p⟫ with h | h
  · have h₀ : (0 : V) ∈ part L B p := ⟨active_zero L p, by simp [B]⟩
    have hside := forced_side hm hc hp.1.1 (part_finite hc B hp.1.1)
      (fun _ ha => ha.1) h₀ hl (-y) (by norm_num : (0 : ℝ) ≤ 1.5086)
      (by norm_num : (0 : ℝ) ≤ 0.5086)
      (by rw [inner_neg_left, inner_sub_right, inner_zero_right]; linarith)
      (fun x hx => by
        have hle : ⟪y,x⟫ ≤ 1 := hx.2
        rw [inner_neg_left, inner_sub_right]
        linarith)
    rw [q_neg] at hside
    norm_num at hside
    linarith
  · have hw' : w ∈ part L (fun x => ¬ B x) p :=
      ⟨face_active hw hp.1, by unfold B; linarith⟩
    have hside := forced_side hm hc hp.1.1 (part_finite hc (fun x => ¬ B x) hp.1.1)
      (fun _ ha => ha.1) hw' hh' y (by norm_num : (0 : ℝ) ≤ 1.4914)
      (by norm_num : (0 : ℝ) ≤ 0.4914)
      (by rw [inner_sub_right]; linarith)
      (fun x hx => by
        have hle := (integer_gap (hy x hx.1.1)).resolve_left hx.2
        rw [inner_sub_right]
        linarith)
    norm_num at hside
    linarith

end Dual
end
end Leech24
