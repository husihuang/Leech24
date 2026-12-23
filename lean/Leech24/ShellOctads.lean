import Leech24.ShellPairs
import Leech24.ModelQuotient

/-!
# Lower bound for the first shell, II. Even sign patterns on octads
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

def weights : Finset ℕ := {0,2,4,6,8}
def evenSub (s : Finset Ax) := s.powerset.filter fun t => t.card ∈ weights

theorem evenSub_card (hs : s.card = 8) : (evenSub s).card = 128 := by
  have he (k : ℕ) : {t ∈ s.powerset | t.card = k} = s.powersetCard k := by
    ext; simp
  rw [evenSub,← Finset.sum_card_fiberwise_eq_card_filter _ _ Finset.card]
  simp only [he,Finset.card_powersetCard,hs]
  decide

theorem evenSub_info (ht : t ∈ evenSub s) : t ⊆ s ∧ 2 ∣ (t.card:ℤ) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ht
  refine ⟨Finset.mem_powerset.mp h₁,?_⟩
  simp only [weights,Finset.mem_insert,Finset.mem_singleton] at h₂
  omega

theorem half_rep_eq {z w : ZVec} (he : half c + iv z = half d + iv w) : c = d :=
  half_rep_unique (v := 0) (by rw [he,sub_self,map_zero])

theorem signedHalf_inj (he : signedHalf c s = signedHalf d t) : c = d ∧ s = t := by
  have hh := half_rep_eq he
  subst d
  exact ⟨rfl,mask_inj (neg_injective (iv_injective (add_left_cancel he)))⟩

def octads (h : Golay C) :=
  (shell h.halfLattice 8).biUnion fun c => (evenSub (supp c)).image (signedHalf c)

theorem octads_card (h : Golay C) : (octads h).card = 97152 := by
  rw [octads,inj_card (shell h.halfLattice 8) (fun c => evenSub (supp c)) signedHalf 128
    (fun _ hc => evenSub_card (mem_shell.mp hc).2)
    (fun _ _ _ _ _ _ _ _ he => signedHalf_inj he),h.recovered_good.octads]

theorem octads_mem {h : Golay C} (hx : x ∈ octads h) :
    ∃ c ∈ C, c ≠ 0 ∧ ∃ z, 2 ∣ tot z ∧ x = half c + iv z ∧ q x = 2 := by
  obtain ⟨c,hc,ht⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t,h₁,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨h₁,h₂⟩ := evenSub_info h₁
  rw [mem_shell,h.recovery] at hc
  refine ⟨_,hc.1,fun he => ?_,-mask t,by rw [map_neg,tot_mask]; omega,rfl,?_⟩
  · rw [he,supp_zero,Finset.card_empty] at hc
    exact (by decide : (0:ℕ) ≠ 8) hc.2
  have ht' := signedHalf_norm h₁
  rw [wt_card,hc.2] at ht'
  norm_num at ht'; linarith

end Shell

end
end Leech24.Frame
