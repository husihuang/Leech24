import Leech24.Steiner

/-!
# Weights in a self-orthogonal perfect extension and the octad count
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



structure GoodCode (N : Submodule ℤ Space) : Prop where
  dist : DistanceEight N
  orth : SelfOrth N
  size : Nat.card (code N) = 4096
  one : (1:Word) ∈ code N

def shell (N : Submodule ℤ Space) (n : ℕ) :=
  Finset.univ.filter (fun c : Word => c ∈ code N ∧ (supp c).card = n)

variable {N : Submodule ℤ Space} {n : ℕ} {c : Word}

@[simp] theorem mem_shell : c ∈ shell N n ↔ c ∈ code N ∧ (supp c).card = n := by
  simp [shell]

theorem octad_iff : c ∈ shell N 8 ↔ Octad N c := mem_shell

namespace GoodCode
variable (h : GoodCode N)

include h in
theorem weights (hc : c ∈ code N) :
    (supp c).card = 0 ∨ (supp c).card = 8 ∨ (supp c).card = 12 ∨
      (supp c).card = 16 ∨ (supp c).card = 24 := by
  by_cases hz : c = 0
  · simp [hz]
  by_cases ho : c = 1
  · simp [ho,Ax]
  have hv := h.orth c hc c hc
  rw [bits_self,wt_card] at hv
  have hd := supp_size h.dist hc hz
  have hc' := (code N).add_mem hc h.one
  have hu := supp_size h.dist hc' (mt add_inj_zero.mp ho)
  have ha := exclude_ten h.dist h.size h.orth hc
  have hb := exclude_ten h.dist h.size h.orth hc'
  have hh := support_complement c
  omega

include h in
theorem divisible_four (hc : c ∈ code N) : 4 ∣ wt c := by
  rw [wt_card]
  have := h.weights hc
  omega

include h in
theorem through (s : Finset Ax) (hs : s.card = 5) :
    ∃! c, c ∈ shell N 8 ∧ s ⊆ supp c := by
  simp only [octad_iff]
  exact steiner h.dist h.size hs

include h in
theorem octads : (shell N 8).card = 759 := by
  let t : Word → Finset (Finset Ax) := fun c => (supp c).powersetCard 5
  have hd : (shell N 8 : Set Word).PairwiseDisjoint t := by
    intro c hc d hd hn
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨h₁,he⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨h₂,_⟩ := Finset.mem_powersetCard.mp ht
    exact hn (octad_unique h.dist (octad_iff.mp hc) (octad_iff.mp hd) he h₁ h₂)
  have he : (shell N 8).biUnion t = (Finset.univ : Finset Ax).powersetCard 5 := by
    ext s
    rw [Finset.mem_biUnion,Finset.mem_powersetCard]
    constructor
    · rintro ⟨c,_,hc⟩
      exact ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hc).2⟩
    · rintro ⟨_,hs⟩
      obtain ⟨c,⟨hc,hv⟩,_⟩ := h.through s hs
      exact ⟨c,hc,Finset.mem_powersetCard.mpr ⟨hv,hs⟩⟩
  have hh := congrArg Finset.card he
  rw [Finset.card_biUnion hd,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at hh
  have ht (c : Word) (hc : c ∈ shell N 8) : (t c).card = 56 := by
    unfold t
    rw [Finset.card_powersetCard,
      (mem_shell.mp hc).2]
    decide
  rw [Finset.sum_congr rfl ht,Finset.sum_const,smul_eq_mul,
    show Nat.choose 24 5 = 42504 by decide] at hh
  omega

include h in
theorem complement_count (a b : ℕ) (h₀ : a+b = 24) :
    (shell N a).card = (shell N b).card := by
  have hv (u v : ℕ) (he : u+v = 24) (c : Word) (hc : c ∈ shell N u) :
      c+1 ∈ shell N v := by
    obtain ⟨h₁,h₂⟩ := mem_shell.mp hc
    exact mem_shell.mpr ⟨(code N).add_mem h₁ h.one,by have := support_complement c; omega⟩
  have hr (c : Word) : c+1+1 = c := by rw [add_assoc,double_word,add_zero]
  exact Finset.card_bij' (fun c _ => c+1) (fun c _ => c+1)
    (hv a b h₀) (hv b a (by omega)) (fun c _ => hr c) (fun c _ => hr c)

end GoodCode

end
end Leech24.Frame
