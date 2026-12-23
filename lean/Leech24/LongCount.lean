import Leech24.LineLabels

/-!
# At most twenty-four relevant long lines per class
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {g r : ℝ} {u v : V} {c l : Set V}

theorem h_long {t : ℝ} (h₀ : 0 ≤ t) (ht : t ≤ 0.06) : 0.926 ≤ Window.h t := by
  rw [Window.h, le_sub_comm, div_le_iff₀ (by linarith : 0 < 1 + 2*t)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 23*t + 1.232 by linarith)]

theorem h_short {t : ℝ} (h₀ : -0.06 ≤ t) (ht : t ≤ 0) : 0.905 ≤ Window.h t := by
  rw [Window.h, le_sub_comm, div_le_iff₀ (by linarith : 0 < 1 + 2*t)]
  nlinarith

variable [FiniteDimensional ℝ V]

theorem label_sum (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (s : Finset (Set V)) (c : Set V)
    (hs : ∀ l ∈ s, ClassLine L l ∧ SameClass L (rep c) (rep l) ∧ |dev l| ≤ 2) :
    ∑ l ∈ s, Window.h (dev l / 8) ≤ 24 := by
  let v (i : ↥s) := rep i.val
  let t (i : ↥s) := dev i.val / 8
  have ht (i : ↥s) : Window.small (t i) := Window.range (hs i i.property).2.2
  rw [Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  have he (i : ↥s) : Window.h (dev i.val / 8) = 24 - 23 * Window.b (t i) :=
    Window.trace_weight (ht i)
  simp_rw [he]
  refine trace_bound_24 hd v (fun i => Window.c (t i)) (fun i => Window.b (t i))
    (fun i => Window.b_pos (ht i)) (fun i => Window.diagonal (q (v i)) (ht i)) ?_
  intro i j hij
  obtain ⟨⟨hi,_⟩,hei,_⟩ := hs i i.property
  obtain ⟨⟨hj,hj'⟩,hej,_⟩ := hs j j.property
  have hn : pair (v i) ≠ pair (v j) := fun h => hij (Subtype.ext (hi.symm.trans (h.trans hj)))
  have hne := not_or.mp (mt pair_eq.mpr hn)
  exact Window.pair_bound (ht i) (ht j) (Window.inner_bound hm hj'
    (hei.symm.trans hej) hne.1 hne.2)

variable [DiscreteTopology L]

theorem long_count (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hg : 0 < g) (hg' : g ≤ 0.08) (hc : c ∈ centers L) :
    (longs L g 6 c).card ≤ 24 := by
  let s := longs L g 6 c
  rcases s.eq_empty_or_nonempty with he | ⟨l,hl⟩
  · change s.card ≤ 24
    simp [he]
  have hd₀ := (mem_center.mp hc).2.2
  have hd₁ : -0.48 ≤ dev c := by
    linarith [long_lower hm hg hc hl,(mem_long.mp hl).2.2.2]
  have hn : c ∉ s := by
    intro h
    linarith [(mem_long.mp h).2.2.1]
  have ht : ∑ l ∈ insert c s, Window.h (dev l / 8) ≤ 24 := by
    apply label_sum hd hm _ c
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨(mem_center.mp hc).1,SameClass.refl _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    obtain ⟨hh,h₁,h₂,h₃⟩ := mem_long.mp ha
    exact ⟨hh,h₁,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rw [Finset.sum_insert hn] at ht
  have hlo : 0.905 ≤ Window.h (dev c / 8) := h_short (by linarith) (by linarith)
  have hh : ∑ _l ∈ s, (0.926 : ℝ) ≤ ∑ l ∈ s, Window.h (dev l / 8) := by
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨_,_,h₂,h₃⟩ := mem_long.mp ha
    exact h_long (by linarith) (by linarith)
  rw [Finset.sum_const, nsmul_eq_mul] at hh
  change s.card ≤ 24
  by_contra! h
  have hc' : (25 : ℝ) ≤ s.card := by exact_mod_cast (show 25 ≤ s.card by omega)
  linarith


end
end Leech24.Switch
