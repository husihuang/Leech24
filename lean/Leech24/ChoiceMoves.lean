import Leech24.Hadamard

/-!
# Switches of unordered, unoriented quadruples

The adjacent transpositions and one sign change generate all
reorderings and reversals. Each identity below is checked as a
vector identity before passing to unordered pairs.
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

namespace Quad
variable {x : Quad V}

def choices (x : Quad V) : Set (Set (Set V)) := {x.E.labels, x.O.labels}

theorem choices_ab (a b c d : V) :
    choices (mk b a c d) = choices (mk a b c d) := by
  have hE : (mk b a c d).E.labels = (mk a b c d).E.labels := by
    have ha : pair (mk b a c d).E.a = pair (mk a b c d).E.a :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    have hb : pair (mk b a c d).E.b = pair (mk a b c d).E.b :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    have hc : pair (mk b a c d).E.c = pair (mk a b c d).E.d :=
      pair_eq.mpr (.inr (by simp only [E, half]; module))
    have hd : pair (mk b a c d).E.d = pair (mk a b c d).E.c :=
      pair_eq.mpr (.inr (by simp only [E, half]; module))
    ext l
    simp only [labels, ha, hb, hc, hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hO : (mk b a c d).O.labels = (mk a b c d).O.labels := by
    have ha : pair (mk b a c d).O.a = pair (mk a b c d).O.b :=
      pair_eq.mpr (.inr (by simp only [O, change, E, half]; module))
    have hb : pair (mk b a c d).O.b = pair (mk a b c d).O.a :=
      pair_eq.mpr (.inr (by simp only [O, change, E, half]; module))
    have hc : pair (mk b a c d).O.c = pair (mk a b c d).O.c :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hd : pair (mk b a c d).O.d = pair (mk a b c d).O.d :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    ext l
    simp only [labels, ha, hb, hc, hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [choices, choices, hE, hO]

theorem choices_bc (a b c d : V) :
    choices (mk a c b d) = choices (mk a b c d) := by
  have hE : (mk a c b d).E.labels = (mk a b c d).E.labels := by
    have ha : pair (mk a c b d).E.a = pair (mk a b c d).E.a :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    have hb : pair (mk a c b d).E.b = pair (mk a b c d).E.c :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    have hc : pair (mk a c b d).E.c = pair (mk a b c d).E.b :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    have hd : pair (mk a c b d).E.d = pair (mk a b c d).E.d :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    ext l
    simp only [labels, ha, hb, hc, hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hO : (mk a c b d).O.labels = (mk a b c d).O.labels := by
    have ha : pair (mk a c b d).O.a = pair (mk a b c d).O.a :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hb : pair (mk a c b d).O.b = pair (mk a b c d).O.c :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hc : pair (mk a c b d).O.c = pair (mk a b c d).O.b :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hd : pair (mk a c b d).O.d = pair (mk a b c d).O.d :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    ext l
    simp only [labels, ha, hb, hc, hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [choices, choices, hE, hO]

theorem choices_cd (a b c d : V) :
    choices (mk a b d c) = choices (mk a b c d) := by
  have hE : (mk a b d c).E.labels = (mk a b c d).E.labels := by
    have ha : pair (mk a b d c).E.a = pair (mk a b c d).E.a :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    have hb : pair (mk a b d c).E.b = pair (mk a b c d).E.b :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    have hc : pair (mk a b d c).E.c = pair (mk a b c d).E.d :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    have hd : pair (mk a b d c).E.d = pair (mk a b c d).E.c :=
      pair_eq.mpr (.inl (by simp only [E, half]; module))
    ext l
    simp only [labels, ha, hb, hc, hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hO : (mk a b d c).O.labels = (mk a b c d).O.labels := by
    have ha : pair (mk a b d c).O.a = pair (mk a b c d).O.a :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hb : pair (mk a b d c).O.b = pair (mk a b c d).O.b :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hc : pair (mk a b d c).O.c = pair (mk a b c d).O.d :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hd : pair (mk a b d c).O.d = pair (mk a b c d).O.c :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    ext l
    simp only [labels, ha, hb, hc, hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [choices, choices, hE, hO]

theorem choices_negd (a b c d : V) :
    choices (mk a b c (-d)) = choices (mk a b c d) := by
  have hE : (mk a b c (-d)).E.labels = (mk a b c d).O.labels := by
    have ha : pair (mk a b c (-d)).E.a = pair (mk a b c d).O.d :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hb : pair (mk a b c (-d)).E.b = pair (mk a b c d).O.c :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hc : pair (mk a b c (-d)).E.c = pair (mk a b c d).O.b :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hd : pair (mk a b c (-d)).E.d = pair (mk a b c d).O.a :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]))
    ext l
    simp only [labels, ha, hb, hc, hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hO : (mk a b c (-d)).O.labels = (mk a b c d).E.labels := by
    have ha : pair (mk a b c (-d)).O.a = pair (mk a b c d).E.d :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hb : pair (mk a b c (-d)).O.b = pair (mk a b c d).E.c :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hc : pair (mk a b c (-d)).O.c = pair (mk a b c d).E.b :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    have hd : pair (mk a b c (-d)).O.d = pair (mk a b c d).E.a :=
      pair_eq.mpr (.inl (by simp only [O, change, E, half]; module))
    ext l
    simp only [labels, ha, hb, hc, hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [choices, choices, hE, hO, Set.pair_comm]

end Quad

end
end Leech24.Switch
