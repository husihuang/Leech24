import Leech24.ChoiceLabels

/-!
# Reverse multiplicity at most two, Appendix H.4

The preimage is a set of unordered four-element sets of antipodal
pairs. No basis or linear independence assumption appears.
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

namespace Quad
variable {x : Quad V}

variable {y : Quad V}

omit [InnerProductSpace ℝ V] in
@[simp] theorem labels_change (x : Quad V) : labels x.change = labels x := by
  simp only [labels, change, pair_neg]

theorem reverse (hy : Good L y) (h : y.labels ∈ x.choices) : x.labels ∈ y.choices := by
  simp only [choices, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with he | he
  · rw [choices_eq hy he, choices, E_E]
    exact Set.mem_insert _ _
  · rw [choices_eq hy he, choices, E_O, labels_change]
    exact Set.mem_insert _ _

def inputs (L : Submodule ℤ V) (Y : Set (Set V)) :=
  {A | ∃ x : Quad V, Good L x ∧ x.labels = A ∧ Y ∈ x.choices}

theorem reverse_multiplicity (L : Submodule ℤ V) (Y : Set (Set V)) :
    (inputs L Y).Finite ∧ (inputs L Y).ncard ≤ 2 := by
  rcases (inputs L Y).eq_empty_or_nonempty with he | ⟨A, x, hx, _, h⟩
  · simp [he]
  have hw : ∃ y : Quad V, Good L y ∧ y.labels = Y := by
    simp only [choices, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with he | he
    · exact ⟨x.E,hx.E,he.symm⟩
    · exact ⟨x.O,hx.O,he.symm⟩
  obtain ⟨y,hy,rfl⟩ := hw
  have hs : inputs L y.labels ⊆ y.choices := by
    rintro _ ⟨z,_,rfl,hz⟩
    exact reverse hy hz
  have hf : y.choices.Finite := (Set.finite_singleton _).insert _
  refine ⟨hf.subset hs, (Set.ncard_le_ncard hs hf).trans ?_⟩
  simpa using Set.ncard_insert_le y.E.labels {y.O.labels}

omit [InnerProductSpace ℝ V] in
theorem delta_of_pair (he : pair a = pair b) : δ a = δ b := by
  rcases pair_eq.mp he with rfl | rfl
  · rfl
  · rw [delta_neg]

omit [InnerProductSpace ℝ V] in
theorem positive_iff : positive g x ↔ ∀ v, pair v ∈ x.labels → g ≤ δ v := by
  constructor
  · rintro ⟨ha,hb,hc,hd⟩ v hv
    simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h | h | h <;> rw [delta_of_pair h] <;> assumption
  · intro h
    exact ⟨h _ (by simp [labels]),h _ (by simp [labels]),h _ (by simp [labels]),h _ (by simp [labels])⟩

omit [InnerProductSpace ℝ V] in
theorem deep_iff : deep g x ↔ ∃ v, pair v ∈ x.labels ∧ δ v ≤ -2*g := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨_, by simp [labels], h⟩
    · exact ⟨_, by simp [labels], h⟩
    · exact ⟨_, by simp [labels], h⟩
    · exact ⟨_, by simp [labels], h⟩
  · rintro ⟨v,hv,hd⟩
    simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    unfold deep
    rcases hv with h | h | h | h <;> rw [delta_of_pair h] at hd <;> tauto

def switched (g : ℝ) (x : Quad V) :=
  (deep g x.E ∧ positive g x.O) ∨ (positive g x.E ∧ deep g x.O)

theorem switched_congr (h : Good L x) (he : x.labels = y.labels) :
    switched g x ↔ switched g y := by
  rcases Set.pair_eq_pair_iff.mp (choices_eq h he) with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp only [switched,positive_iff,deep_iff,ha,hb]
  · simp only [switched,positive_iff,deep_iff,ha,hb]
    simp only [and_comm, or_comm]

end Quad

end
end Leech24.Switch
