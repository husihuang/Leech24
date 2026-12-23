import Leech24.DualSlices
import Leech24.Parity

/-!
# Odd heights in a parity class

No primitivity assumption is needed. If all heights were even,
the preliminary dual bound applied to the halved vector would already
give a contradiction.
-/
namespace Leech24.Dual
noncomputable section
open Module Voronoi
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {v w y : V}

def oddHeight (y v : V) : Prop := integral ((⟪y,v⟫ - 1)/2)

theorem transfer_odd (hy : Dual L y) (hv : oddHeight y v) (hc : SameClass L v w) :
    oddHeight y w := by
  obtain ⟨z, hz, he⟩ := hc
  have ht := congrArg (fun x => ⟪y,x⟫) he
  simp only [inner_sub_right, inner_add_right] at ht
  obtain ⟨k,hk⟩ := integral.sub hv (hy _ hz)
  exact ⟨k, by linarith⟩

theorem short_height (hl : q y ≤ 2.56) (hw : q w ≤ 8) : -5 < ⟪y,w⟫ ∧ ⟪y,w⟫ < 5 := by
  have hh := (inner_sq_le y w).trans (mul_le_mul hl hw (q_nonneg _) (by norm_num))
  constructor <;> nlinarith

theorem half_point (hw : w ∈ shell8 L v) (he : q w = 8) (hv : q v = 8) :
    (1/2 : ℝ) • (v-w) ∈ active L ((1/2 : ℝ) • v) := by
  obtain ⟨z,hz,h⟩ := hw.1.2
  refine active_iff.mpr ⟨?_, ?_⟩
  · rwa [h, ← two_smul ℝ z, smul_smul, show (1/2 : ℝ)*2 = 1 by norm_num, one_smul]
  · rw [← smul_sub, show v-w-v = -w by abel, q_smul, q_neg, q_smul, hv, he]

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem exists_odd (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hy : Dual L y) (hne : y ≠ 0) (hl : q y ≤ 2.56) :
    ∃ v ∈ L, oddHeight y v := by
  by_contra! h
  have ht : Dual L ((1/2 : ℝ) • y) := by
    intro v hv
    obtain ⟨n,hn⟩ := hy _ hv
    rcases Int.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · refine ⟨k, ?_⟩
      rw [real_inner_smul_left, hn, hk]
      push_cast
      ring
    · exfalso
      apply h v hv
      refine ⟨k, ?_⟩
      rw [hn, hk]
      push_cast
      ring
  have hh := coarse_min hd hm hc ht (smul_ne_zero (by norm_num) hne)
  rw [q_smul] at hh
  linarith

theorem odd_short (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hy : Dual L y) (hl : q y ≤ 2.56)
    (hv : v ∈ L) (ho : oddHeight y v) :
    ∃ w ∈ paritySet L v, q w < 8 := by
  by_contra! hall
  obtain ⟨x,hx,he,hq⟩ := parity_representative hc hv
  have hh (w : V) (hw : w ∈ paritySet L x) : 8 ≤ q w := hall _ ⟨hw.1, he.trans hw.2⟩
  have hxq : q x = 8 := by linarith [hh _ ⟨hx,SameClass.refl x⟩]
  let p := (1/2 : ℝ) • x
  have hp : p ∈ cell L := (face_midpoint hm hx hxq.le).1
  have hf := active_finite hc hp
  have hin : (shell8 L x).ncard ≤ (active L p).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun w => (1/2 : ℝ) • (x-w))
      (fun w hw => half_point hw (le_antisymm hw.2 (hh _ hw.1)) hxq) ?_ hf
    intro u _ w _ huw
    exact sub_right_injective (smul_right_injective _ (by norm_num : (1/2 : ℝ) ≠ 0) huw)
  have hn : (shell8 L x).ncard = 48 := by
    have hc' := (long_counts hm hc hx hh).2
    rw [hd] at hc'
    exact hc'
  have hodd : integral (⟪y,p⟫-1/2) := by
    unfold p
    rw [real_inner_smul_right,
      show (1/2 : ℝ)*⟪y,x⟫ - 1/2 = (⟪y,x⟫-1)/2 by ring]
    exact transfer_odd hy ho he
  let s := hf.toFinset
  have hs (v : V) : v ∈ s ↔ v ∈ active L p := Set.Finite.mem_toFinset _
  have hle := heights_two_sides hm (by norm_num : (0 : ℝ) ≤ 2) le_rfl s p y
    (fun u hu => by
      obtain ⟨h₁, h₂⟩ := active_iff.mp ((hs _).mp hu)
      exact ⟨h₁,h₂.trans_le (cell_bound hc hp)⟩)
  have hlow : ∑ _u ∈ s, (1/4 : ℝ) ≤ ∑ u ∈ s, ⟪y,u-p⟫^2 := by
    refine Finset.sum_le_sum fun u hu => ?_
    rw [inner_sub_right]
    exact half_gap hodd hy u ((hs _).mp hu).1
  rw [hn, Set.ncard_eq_toFinset_card _ hf] at hin
  have hn' : (48 : ℝ) ≤ s.card := by exact_mod_cast hin
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  linarith

theorem unit_class (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hy : Dual L y) (hl : q y ≤ 2.56)
    (hv : v ∈ L) (ho : oddHeight y v) :
    ∃ w ∈ paritySet L v, q w < 8 ∧ ⟪y,w⟫ = 1 := by
  obtain ⟨w,hw,hq⟩ := odd_short hd hm hc hy hl hv ho
  obtain ⟨k,hk⟩ := transfer_odd hy ho hw.2
  obtain ⟨h₁,h₂⟩ := short_height hl hq.le
  have h₃ : ⟪y,w⟫ ≠ 3 := fun h => (not_lt.mpr hl) (height_three hd hm hc hy hw.1 hq.le h)
  have h₄ : ⟪y,w⟫ ≠ -3 := by
    intro h
    apply not_lt.mpr hl
    exact height_three hd hm hc hy (L.neg_mem hw.1) (by rw [q_neg]; exact hq.le)
      (by rw [inner_neg_right, h]; norm_num)
  have hbound : -3 < k ∧ k < 2 := by
    exact_mod_cast (show -3 < (k : ℝ) ∧ (k : ℝ) < 2 by constructor <;> linarith)
  rcases (show k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl | rfl
  · norm_num at hk
    exact (h₄ (by linarith)).elim
  · norm_num at hk
    exact ⟨-w, ⟨L.neg_mem hw.1, hw.2.neg hw.1⟩, by rwa [q_neg], by rw [inner_neg_right]; linarith⟩
  · norm_num at hk
    exact ⟨w,hw,hq,by linarith⟩
  · norm_num at hk
    exact (h₃ (by linarith)).elim

end
end Leech24.Dual
