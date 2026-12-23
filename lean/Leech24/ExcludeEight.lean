import Leech24.SevenBounds

/-!
# No element of order eight in the frame quotient
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V}

theorem no_eight (hN : ExactGrid N) (h₄ : Doubles N)
    (hm : DistanceEight N) (hc : 1024 ≤ Nat.card (code N))
    (hF : LargeImage N F) (hf : frobSq F ≤ (3/4)^2) (hb : budget F ≤ 3/4) :
    NoEight N := by
  have h := no_nearest hN hm (by omega) hF hf
  intro g hg he
  have ho := fourth_one h₄ hg he
  obtain ⟨d,a,ha⟩ := eighth_affine h₄ hg he
  have hs := seven_card hm ho hc a (fun c => eighth_weight hN h hF hf hb (ha c))
    (fun c => eighth_odd hN h (ha c))
  let P (c : code N) := signIso d (eighth (a+c.val)) ∈ N
  have hw (c) (h : c ∈ seven N a) : wt (a+c.val) = 7 := (Finset.mem_filter.mp h).2
  have ht : frobSq (orient F d) ≤ (3/4)^2 := by rwa [orient_frob]
  have h₁ : ((seven N a).filter P).card ≤ 1 := by
    apply seven_direct_cap hm ht (a := a) (fun c h => hw _ (Finset.mem_filter.mp h).1)
    intro c h
    obtain ⟨hh,hp⟩ := Finset.mem_filter.mp h
    exact seventh_direct hF (hw _ hh) hp
  have h₂ : ((seven N a).filter (fun c => ¬ P c)).card ≤ 4 := by
    apply seven_corrected_cap hm ht (a := a) (fun c h => hw _ (Finset.mem_filter.mp h).1)
    intro c h
    obtain ⟨hh,hp⟩ := Finset.mem_filter.mp h
    exact seventh_corrected hN hF hf hb (hw _ hh) (ha c) hp
  have heq : (seven N a).filter P ∪ (seven N a).filter (fun c => ¬ P c) = seven N a := by
    ext c
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  have hh := Finset.card_union_le ((seven N a).filter P) ((seven N a).filter (fun c => ¬ P c))
  rw [heq] at hh
  omega

theorem dyadic_conclusion {G : Type*} [AddCommGroup G] (p : Projection grid N G)
    (hn : Nat.card G = 8192) (hN : ExactGrid N) (h₄ : Doubles N)
    (hc : 1024 ≤ Nat.card (code N)) (hF : LargeImage N F) (hf : frobSq F ≤ (3/4)^2)
    (hb : budget F < 0.745) :
    MinSq (N : Set Space) 2 ∧ GoodCode N ∧
      ∃ d, ∀ x, x ∈ N ↔ √2 • signIso d x ∈ Leech (code N) := by
  have hm := code_distance hN (ordinary_min hF hf) hF hb
  have h := no_nearest hN hm (by omega) hF hf
  have h₈ := no_eight hN h₄ hm hc hF hf (by linarith)
  refine ⟨?_,equation_D2 p hn hN hm h₄ h₈ h⟩
  intro x hx hne
  rcases h₈.order_cases p hn hx with ha|ha
  · exact half_min hN hm hx ha hne
  · exact h.four_min h₄ _ hx ha

end
end Leech24.Frame
