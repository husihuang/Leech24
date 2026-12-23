import Leech24.HeightSides

/-!
# The last point with a squared distance up to 2.011
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}

variable {s : Finset V} {R c B : ℝ} {e : V → ℝ}

def tax (z x : V) : ℝ := if x=z then 0.011 else 0

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem tax_le (h : s.card ≤ 25) (z : V) (b : V → ℝ) :
    (∑ x ∈ s, b x*tax z x)*(∑ x ∈ s, b x) ≤ 0.055*(∑ x ∈ s, b x^2) := by
  have ht := sq_sum_le_card_mul_sum_sq (s := s) (f := b)
  have hu := ht.trans (mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ 25 by exact_mod_cast h)
    (sum_nonneg fun x _ => sq_nonneg _))
  simp only [tax,mul_ite,mul_zero,sum_ite_eq']
  split
  · rename_i hz
    have hh := single_le_sum (f := fun x => b x ^ 2) (fun _ _ => sq_nonneg _) hz
    linarith only [hu,hh,sq_nonneg (5*b z - ∑ x ∈ s, b x)]
  rw [zero_mul]
  exact mul_nonneg (by norm_num) (sum_nonneg fun x _ => sq_nonneg _)

theorem extra_side (hm : MinSq (L : Set V) 4) (hz : z ∈ L)
    (hd : ∀ x ∈ s, x ∈ L ∧ q (x-p) ≤ 2.000001)
    (hu : q (z-p) ≤ 2.011) (hh : s.card = 24) (hn : z ∉ s)
    (hyp : 0 ≤ ⟪y,z-p⟫) :
    (∑ x ∈ insert z s, ⟪y,x-p⟫^2) ≤ (4+50*0.000001+0.055)*q y := by
  let t := insert z s
  let P (x) := 0 ≤ ⟪y,x-p⟫
  have hc : t.card = 25 := by unfold t; rw [card_insert_of_notMem hn,hh]
  have hh₁ : (t.filter P).card ≤ 25 := (card_filter_le _ _).trans_eq hc
  have hh₂ : (t.filter fun x => ¬ P x).card ≤ 25 := (card_filter_le _ _).trans_eq hc
  have h1 : Distances L (t.filter P) p 2 0.000001 (tax z) := by
    intro x hx
    rcases mem_insert.mp (mem_filter.mp hx).1 with rfl|hx'
    · exact ⟨hz,by rw [tax,if_pos rfl]; linarith only [hu]⟩
    have ha := hd x hx'
    refine ⟨ha.1,?_⟩
    unfold tax; split <;> linarith only [ha.2]
  have h2 (x) (hx : x ∈ t.filter fun x => ¬ P x) : x ∈ L ∧ q (x-p) ≤ 2+0.000001 := by
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    rcases mem_insert.mp hx with rfl|ha
    · exact (hx' hyp).elim
    exact ⟨(hd _ ha).1,by linarith only [(hd _ ha).2]⟩
  have h₁ := height_bound (y := y) hm h1 le_rfl (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 0.055) (fun _ h => (mem_filter.mp h).2) (tax_le hh₁ z)
  have h₂ := side (y := -y) hm h2 le_rfl (by norm_num) (by norm_num) (fun x hx => by
    rw [inner_neg_left]; exact neg_nonneg.mpr (le_of_not_ge (mem_filter.mp hx).2))
  simp only [inner_neg_left,neg_sq,q_neg] at h₂
  have hsum := add_le_add h₁ h₂
  rw [sum_filter_add_sum_filter_not] at hsum
  apply hsum.trans
  have ha : ((t.filter P).card:ℝ) ≤ 25 := by exact_mod_cast hh₁
  have hb : ((t.filter fun x => ¬ P x).card:ℝ) ≤ 25 := by exact_mod_cast hh₂
  linarith only [mul_le_mul_of_nonneg_left ha (q_nonneg y),mul_le_mul_of_nonneg_left hb (q_nonneg y)]

theorem extra_height (hm : MinSq (L : Set V) 4) (hz : z ∈ L)
    (hd : ∀ x ∈ s, x ∈ L ∧ q (x-p) ≤ 2.000001)
    (hu : q (z-p) ≤ 2.011) (hh : s.card = 24) (hn : z ∉ s) (y : V) :
    (∑ x ∈ insert z s, ⟪y,x-p⟫^2) ≤ (4+50*0.000001+0.055)*q y := by
  rcases le_total 0 ⟪y,z-p⟫ with h|h
  · exact extra_side hm hz hd hu hh hn h
  simpa only [inner_neg_left,neg_sq,q_neg] using extra_side (y := -y) hm hz hd hu hh hn
    (by rw [inner_neg_left]; exact neg_nonneg.mpr h)

end
end Leech24.Relaxed
