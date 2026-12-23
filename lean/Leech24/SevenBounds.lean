import Leech24.WeightSmall
import Leech24.GramCapacity

/-!
# Pairwise overlaps and the two capacities at weight seven
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {a d : Word} {s : Finset (code N)}

theorem affine_overlap (hm : DistanceEight N) {c e : code N}
    (hc : wt (a+c.val) = 7) (he : wt (a+e.val) = 7) (hn : c ≠ e) :
    0 ≤ (meet (a+c.val) (a+e.val) : ℝ) ∧ (meet (a+c.val) (a+e.val) : ℝ) ≤ 3 := by
  have hv := hm _ ((code N).add_mem c.property e.property)
    (fun h => hn (Subtype.ext (add_inj_zero.mp h)))
  have h := wt_add (a+c.val) (a+e.val)
  rw [add_add_add_comm,double_word,zero_add,hc,he] at h
  constructor
  · rw [meet_card,Int.cast_natCast]; exact Nat.cast_nonneg _
  · exact_mod_cast (show meet (a+c.val) (a+e.val) ≤ 3 by omega)

theorem seven_direct_cap (hm : DistanceEight N) (hf : frobSq F ≤ (3/4)^2)
    (hw : ∀ c ∈ s, wt (a+c.val) = 7)
    (hl : ∀ c ∈ s, 3/4 ≤ dev F (affinePoint (a+c.val) (1/2))) : s.card ≤ 1 := by
  by_contra! hn
  have hp : (2:ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
  have h := gram_cap s (fun c => affinePoint (a+c.val) (1/2)) (D := 25/16) (M := 1/4)
    (fun c hc => by rw [affinePoint_q,hw c hc]; norm_num)
    (fun c hc e he hne => by
      obtain ⟨h₀,h₁⟩ := affine_overlap hm (hw c hc) (hw e he) hne
      rw [affinePoint_inner,hw c hc,hw e he]
      push_cast
      nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]) hf hl (by norm_num)
    (Finset.card_pos.mp (by omega))
  linarith

theorem seven_corrected_cap (hm : DistanceEight N) (hf : frobSq F ≤ (3/4)^2)
    (hw : ∀ c ∈ s, wt (a+c.val) = 7)
    (hl : ∀ c ∈ s, 2/7 ≤ dev F (affinePoint (a+c.val) (5/14))) : s.card ≤ 4 := by
  by_contra! hn
  have hp : (5:ℝ) ≤ s.card := by exact_mod_cast (show 5 ≤ s.card by omega)
  have h := gram_cap s (fun c => affinePoint (a+c.val) (5/14)) (D := 81/196) (M := 1/16)
    (fun c hc => by rw [affinePoint_q,hw c hc]; norm_num)
    (fun c hc e he hne => by
      obtain ⟨h₀,h₁⟩ := affine_overlap hm (hw c hc) (hw e he) hne
      rw [affinePoint_inner,hw c hc,hw e he]
      push_cast
      nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]) hf hl (by norm_num)
    (Finset.card_pos.mp (by omega))
  linarith

end
end Leech24.Frame
