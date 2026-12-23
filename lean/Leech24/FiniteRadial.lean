import Leech24.LineLabels

/-!
# Extending a sum over finitely many labels to all lattice vectors
-/
namespace Leech24.Switch
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {g r : ℝ} {u v : V} {c l : Set V}

omit [InnerProductSpace ℝ V] in
theorem hasSum_on_finset (s : Finset V) (f : V → ℝ) (hs : ∀ v ∈ s, v ∈ L)
    (hf : ∀ v ∈ L, v ∉ s → f v = 0) :
    HasSum (fun v : L => f v.val) (∑ v ∈ s, f v) := by
  let g : ↥s → L := fun v => ⟨v.val,hs _ v.property⟩
  have hi : Function.Injective g :=
    fun _ _ h => Subtype.ext (congrArg (fun v : L => v.val) h)
  rw [← hi.hasSum_iff, Finset.sum_subtype s (p := fun v => v ∈ s) (fun _ => Iff.rfl)]
  · exact hasSum_fintype _
  · intro v hv
    exact hf _ v.property (fun h => hv ⟨⟨v.val,h⟩,rfl⟩)

def both (l : Set V) : Finset V := {rep l,-rep l}

omit [InnerProductSpace ℝ V] in
theorem both_pair (hl : ClassLine L l) (hv : v ∈ both l) : pair v = l := by
  simp only [both,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with he | he
  · rw [he,hl.1]
  · rw [he,pair_neg,hl.1]

theorem radial_labels (s : Finset (Set V)) (f : ℝ → ℝ)
    (hs : ∀ l ∈ s, ClassLine L l ∧ rep l ≠ 0)
    (hf : ∀ v ∈ L, pair v ∉ s → f (q v) = 0) :
    HasSum (fun v : L => f (q v.val)) (2 * ∑ l ∈ s, f (q (rep l))) := by
  have hdis : s.toSet.PairwiseDisjoint both := by
    intro a ha b hb hn
    exact Finset.disjoint_left.mpr fun v h₁ h₂ =>
      hn ((both_pair (hs a ha).1 h₁).symm.trans (both_pair (hs b hb).1 h₂))
  have h₁ (v) (hv : v ∈ s.biUnion both) : v ∈ L := by
    obtain ⟨l,hl,hv'⟩ := Finset.mem_biUnion.mp hv
    have h := (hs _ hl).1
    exact closed_mem ((both_pair h hv').trans h.1.symm) h.2
  have h₂ (v) (hv : v ∈ L) (hn : v ∉ s.biUnion both) : f (q v) = 0 := by
    apply hf _ hv
    intro he
    apply hn
    refine Finset.mem_biUnion.mpr ⟨pair v,he,?_⟩
    simpa only [both,Finset.mem_insert,Finset.mem_singleton] using
      pair_eq.mp (rep_pair v).symm
  have he : ∑ v ∈ s.biUnion both, f (q v) = 2 * ∑ l ∈ s, f (q (rep l)) := by
    rw [Finset.sum_biUnion hdis,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hn := ne_neg (hs _ hl).2
    simp [both,hn,two_mul]
  rw [← he]
  exact hasSum_on_finset _ (fun v => f (q v)) h₁ h₂


end
end Leech24.Switch
