import Leech24.ChoiceMoves

/-!
# Transport of choices through the four unordered labels

A direct matching proof permits the labels to be sets of vectors,
without assuming that the linear map on the four columns is injective.
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

namespace Quad
variable {x : Quad V}

theorem choices_negc (a b c d : V) :
    choices (mk a b (-c) d) = choices (mk a b c d) := by
  rw [choices_cd a b d (-c), choices_negd, choices_cd a b c d]

theorem choices_negb (a b c d : V) :
    choices (mk a (-b) c d) = choices (mk a b c d) := by
  rw [choices_bc a c (-b) d, choices_negc, choices_bc a b c d]

theorem choices_nega (a b c d : V) :
    choices (mk (-a) b c d) = choices (mk a b c d) := by
  rw [choices_ab b (-a) c d, choices_negb, choices_ab a b c d]

theorem align_a (a b c d v : V) (hv : pair v ∈ (mk a b c d).labels) :
    ∃ b' c' d' : V, (mk v b' c' d').labels = (mk a b c d).labels ∧
      (mk v b' c' d').choices = (mk a b c d).choices := by
  simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with h | h | h | h
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨b,c,d, ?_, by rfl⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
    · refine ⟨b,c,d, ?_, by rw [choices_nega a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨a,c,d, ?_, by rw [choices_ab a b c d]⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨a,c,d, ?_, by rw [choices_nega b a c d, choices_ab a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨a,b,d, ?_, by rw [choices_ab a c b d, choices_bc a b c d]⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨a,b,d, ?_, by rw [choices_nega c a b d, choices_ab a c b d, choices_bc a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨a,b,c, ?_, by rw [choices_ab a d b c, choices_bc a b d c, choices_cd a b c d]⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨a,b,c, ?_, by rw [choices_nega d a b c, choices_ab a d b c, choices_bc a b d c, choices_cd a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

theorem align_b (a b c d v : V) (hv : pair v ∈ (mk a b c d).labels)
    (ha : pair v ≠ pair a) :
    ∃ c' d' : V, (mk a v c' d').labels = (mk a b c d).labels ∧
      (mk a v c' d').choices = (mk a b c d).choices := by
  simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff, ha, false_or] at hv
  rcases hv with h | h | h
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨c,d, ?_, by rfl⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
    · refine ⟨c,d, ?_, by rw [choices_negb a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨b,d, ?_, by rw [choices_bc a b c d]⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨b,d, ?_, by rw [choices_negb a c b d, choices_bc a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨b,c, ?_, by rw [choices_bc a b d c, choices_cd a b c d]⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨b,c, ?_, by rw [choices_negb a d b c, choices_bc a b d c, choices_cd a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

theorem align_c (a b c d v : V) (hv : pair v ∈ (mk a b c d).labels)
    (ha : pair v ≠ pair a)
    (hb : pair v ≠ pair b) :
    ∃ d' : V, (mk a b v d').labels = (mk a b c d).labels ∧
      (mk a b v d').choices = (mk a b c d).choices := by
  simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff, ha, hb, false_or] at hv
  rcases hv with h | h
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨d, ?_, by rfl⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
    · refine ⟨d, ?_, by rw [choices_negc a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
  · rcases pair_eq.mp h with heq | heq <;> subst v
    · refine ⟨c, ?_, by rw [choices_cd a b c d]⟩
      ext l
      simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · refine ⟨c, ?_, by rw [choices_negc a b d c, choices_cd a b c d]⟩
      ext l
      simp only [labels, pair_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

theorem choices_eq (h : Good L x) {y : Quad V} (he : labels x = labels y) :
    choices x = choices y := by
  obtain ⟨u,v,w,he₁,h₁⟩ := align_a y.a y.b y.c y.d x.a (by rw [← he]; simp [labels])
  have hb : pair x.b ∈ (mk x.a u v w).labels := by rw [he₁, ← he]; simp [labels]
  obtain ⟨r,s,he₂,h₂⟩ := align_b x.a u v w x.b hb h.ab.ne.symm
  have hc : pair x.c ∈ (mk x.a x.b r s).labels := by rw [he₂,he₁,← he]; simp [labels]
  obtain ⟨t,he₃,h₃⟩ := align_c x.a x.b r s x.c hc h.ac.ne.symm h.bc.ne.symm
  have hd : pair x.d ∈ (mk x.a x.b x.c t).labels := by rw [he₃,he₂,he₁,← he]; simp [labels]
  simp only [labels, Set.mem_insert_iff, Set.mem_singleton_iff, h.ad.ne.symm,
    h.bd.ne.symm, h.cd.ne.symm, false_or] at hd
  have ht : x.choices = (mk x.a x.b x.c t).choices := by
    rcases pair_eq.mp hd.symm with rfl | rfl
    · rfl
    · exact (choices_negd _ _ _ _).symm
  exact ht.trans (h₃.trans (h₂.trans h₁))

end Quad

end
end Leech24.Switch
