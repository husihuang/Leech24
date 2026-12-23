import Leech24.Overlap
import Leech24.Multiplicity

/-!
# Choosing signs and adjoining a short representative
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

namespace Quad
variable {x : Quad V}

omit [InnerProductSpace ℝ V] in
theorem bond_replace (h : Bond L a b) (ha : pair c = pair a) (hb : pair d = pair b) :
    Bond L c d := by
  rcases pair_eq.mp ha with rfl | rfl <;> rcases pair_eq.mp hb with rfl | rfl
  · exact h
  · exact h.neg_right
  · exact h.neg_left
  · exact h.neg_left.neg_right

theorem flip (a b : V) : ∃ v, pair v = pair b ∧ cross a v ≤ 0 := by
  rcases le_total (cross a b) 0 with h | h
  · exact ⟨b,rfl,h⟩
  · exact ⟨-b, pair_neg _, by unfold cross at *; rw [inner_neg_right]; linarith⟩

theorem orient (h : Good L x) (hp : positive g x) :
    ∃ y : Quad V, y.labels = x.labels ∧ y.total = x.total ∧
      Good L y ∧ positive g y ∧ star y := by
  obtain ⟨b,hb,hb'⟩ := flip x.a x.b
  obtain ⟨c,hc,hc'⟩ := flip x.a x.c
  obtain ⟨d,hd,hd'⟩ := flip x.a x.d
  refine ⟨mk x.a b c d, ?_, ?_, ?_, ?_, hb',hc',hd'⟩
  · simp only [labels,hb,hc,hd]
  · simp only [total,delta_of_pair hb,delta_of_pair hc,delta_of_pair hd]
  · exact ⟨bond_replace h.ab rfl hb,bond_replace h.ac rfl hc,bond_replace h.ad rfl hd,
      bond_replace h.bc hb hc,bond_replace h.bd hb hd,bond_replace h.cd hc hd⟩
  · simpa only [positive,delta_of_pair hb,delta_of_pair hc,delta_of_pair hd] using hp

omit [InnerProductSpace ℝ V] in
theorem short_pair (hg : 0 < g) {z : V} (hz : z ∈ L) (hn : δ z ≤ -g)
    (ha : a ∈ L) (he : SameClass L z a) (hp : g ≤ δ a) : Bond L z a :=
  ⟨hz,ha,he,fun h => by linarith [delta_of_pair h]⟩

omit [InnerProductSpace ℝ V] in
theorem shallow_exclusive (hg : 0 < g) (hs : shallow g x) :
    ¬ deep g x ∧ ¬ positive g x := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hs
  exact ⟨fun h => by rcases h with h | h | h | h <;> linarith, fun h => by linarith [h.1]⟩

/-- The two preliminary stages will use R = 6g and R = 8g. -/
def stage (L : Submodule ℤ V) (g R : ℝ) :=
  ∀ x : Quad V, Good L x → shallow g x → x.total < R-2*g →
    ¬ positive g x.E ∧ ¬ positive g x.O

theorem first_stage (L : Submodule ℤ V) (g : ℝ) : stage L g (6*g) := by
  intro x _ _ ht
  constructor <;> intro h
  · have hh := h.total_ge
    rw [total_E] at hh
    linarith
  · have hh := h.total_ge
    rw [total_O] at hh
    linarith

theorem second_stage (hg : 0 < g)
    (hs : ∀ x : Quad V, Good L x → positive g x → x.total < 6*g → switched g x) :
    stage L g (8*g) := by
  intro x h hsh ht
  obtain ⟨hd,hp⟩ := shallow_exclusive hg hsh
  constructor
  · intro he
    have hx := hs x.E h.E he (by rw [total_E]; linarith)
    unfold switched at hx
    rw [E_E] at hx
    exact hx.elim (fun hh => hd hh.1) (fun hh => hp hh.1)
  · intro ho
    have hx := hs x.O h.O ho (by rw [total_O]; linarith)
    unfold switched at hx
    rw [E_O, deep_change, positive_change] at hx
    exact hx.elim (fun hh => hd hh.1) (fun hh => hp hh.1)

end Quad

end
end Leech24.Switch
