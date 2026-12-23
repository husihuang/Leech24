import Leech24.Hadamard

/-!
# Signs on a triangle containing three positive lines

The four alternatives correspond to the four signs of product +1.
In the two switches different rows would leave just three terms after
averaging. The three strict hypotheses of match_rows exclude that case.
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

namespace Quad
variable {x : Quad V}

def Tri (r x y z : ℝ) : Prop :=
  x+y+z ≤ r ∨ x-y-z ≤ r ∨ -x+y-z ≤ r ∨ -x-y+z ≤ r

namespace Tri
variable {r u v w X Y Z : ℝ}

theorem match_rows (h₁ : Tri r (X+u) (Y+v) (Z+w)) (h₂ : Tri r (X-u) (Y-v) (Z-w))
    (hx : r < -|X|-|v|-|w|) (hy : r < -|Y|-|u|-|w|) (hz : r < -|Z|-|u|-|v|) :
    Tri r X Y Z := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp (le_refl |u|)
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp (le_refl |v|)
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp (le_refl |w|)
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (le_refl |X|)
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp (le_refl |Y|)
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp (le_refl |Z|)
  rcases h₁ with ha | ha | ha | ha <;> rcases h₂ with hb | hb | hb | hb
  all_goals try (exfalso; linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (.inl (by linarith))
  · exact Or.inr (.inr (.inl (by linarith)))
  · exact Or.inr (.inr (.inr (by linarith)))

theorem lower (h : Tri r X Y Z) : -|X|-|Y|-|Z| ≤ r := by
  rcases h with h | h | h | h <;> linarith [le_abs_self X, le_abs_self Y, le_abs_self Z,
    neg_le_abs X, neg_le_abs Y, neg_le_abs Z]

theorem aligned (h : Tri r X Y Z) (hy : Y ≤ 0) (hz : Z ≤ 0)
    (h₁ : r + |Y| + |Z| < |X|) (h₂ : r + |X| + |Z| < |Y|)
    (h₃ : r + |X| + |Y| < |Z|) : X < 0 ∧ Y < 0 ∧ Z < 0 := by
  have hl := h.lower
  rw [abs_of_nonpos hy, abs_of_nonpos hz] at *
  refine ⟨?_,by linarith,by linarith⟩
  by_contra! hX
  rw [abs_of_nonneg hX] at *
  rcases h with h | h | h | h <;> linarith

end Tri

omit [InnerProductSpace ℝ V] in
theorem Good.some_low (h : Good L x) (hgap : Gap L g) (hn : ¬ positive g x) :
    δ x.a ≤ -g ∨ δ x.b ≤ -g ∨ δ x.c ≤ -g ∨ δ x.d ≤ -g := by
  by_contra! h'
  exact hn ⟨(hgap _ h.ab.left).resolve_left (not_le.mpr h'.1),
    (hgap _ h.ab.right).resolve_left (not_le.mpr h'.2.1),
    (hgap _ h.ac.right).resolve_left (not_le.mpr h'.2.2.1),
    (hgap _ h.ad.right).resolve_left (not_le.mpr h'.2.2.2)⟩

theorem tri_E (h : Good L x) (hgap : Gap L g) (hn : ¬ positive g x.E) :
    Tri (-x.total-4*g) (cross x.c x.d + cross x.a x.b)
      (cross x.b x.d + cross x.a x.c) (cross x.b x.c + cross x.a x.d) := by
  rcases h.E.some_low hgap hn with ha | hb | hc | hd
  · exact Or.inl (by linarith [delta_Ea x])
  · exact Or.inr (.inl (by linarith [delta_Eb x]))
  · exact Or.inr (.inr (.inl (by linarith [delta_Ec x])))
  · exact Or.inr (.inr (.inr (by linarith [delta_Ed x])))

theorem tri_O (h : Good L x) (hgap : Gap L g) (hn : ¬ positive g x.O) :
    Tri (-x.total-4*g) (cross x.c x.d - cross x.a x.b)
      (cross x.b x.d - cross x.a x.c) (cross x.b x.c - cross x.a x.d) := by
  rcases h.O.some_low hgap hn with ha | hb | hc | hd
  · exact Or.inl (by linarith [delta_Oa x])
  · exact Or.inr (.inl (by linarith [delta_Ob x]))
  · exact Or.inr (.inr (.inl (by linarith [delta_Oc x])))
  · exact Or.inr (.inr (.inr (by linarith [delta_Od x])))

/-- Inequality (4) in signed form. -/
theorem triangle (hm : MinSq (L : Set V) 4) (h : Good L x) (hgap : Gap L g)
    (hs : shallow g x) (ht : total x < 6*g)
    (hE : ¬ positive g x.E) (hO : ¬ positive g x.O) :
    Tri (-x.total-4*g) (cross x.c x.d) (cross x.b x.d) (cross x.b x.c) := by
  obtain ⟨_,_,hb,hc,hd⟩ := hs
  apply Tri.match_rows (tri_E h hgap hE) (tri_O h hgap hO) <;> unfold total at *
  · linarith [h.cd.bounds hm, h.ac.bounds hm, h.ad.bounds hm]
  · linarith [h.bd.bounds hm, h.ab.bounds hm, h.ad.bounds hm]
  · linarith [h.bc.bounds hm, h.ab.bounds hm, h.ac.bounds hm]

end Quad

end
end Leech24.Switch
