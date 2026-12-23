import Leech24.Rays

/-!
# Eliminating a dual ray by strictly decreasing the number of positive coordinates
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

namespace Ray
variable {V W : Ray n}

def coord (V : Ray n) (k : Bool × Fin n) := if k.1 then V.u k.2 else V.p k.2
def active (V : Ray n) := univ.filter fun k => 0 < V.coord k

theorem coord_nn (h : V.Feasible) (k : Bool × Fin n) : 0 ≤ V.coord k := by
  unfold coord
  split
  · exact h.2 _
  exact h.1 _

theorem mem_active {k : Bool × Fin n} : k ∈ V.active ↔ 0 < V.coord k := by
  simp only [active,mem_filter,mem_univ,true_and]

theorem sub_coord (V W : Ray n) (t : ℝ) (k : Bool × Fin n) :
    (V.sub W t).coord k = V.coord k - t*W.coord k := by
  unfold coord; rw [sub_u]
  split <;> rfl

theorem active_nonempty (h : 0 < W.a) : W.active.Nonempty := by
  have he : 0 < ∑ i, W.u i := by
    rw [u_sum]
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) h
  obtain ⟨i,hp⟩ : ∃ i, 0 < W.u i := by
    by_contra! hh
    exact he.not_ge (sum_nonpos fun i _ => hh i)
  exact ⟨(true,i),mem_active.mpr hp⟩

theorem step (hv : V.Feasible) (hw : 0 < W.a) (hf : W.Feasible) (hs : W.active ⊆ V.active) :
    ∃ t : ℝ, 0 < t ∧ (V.sub W t).Feasible ∧ (V.sub W t).active.card < V.active.card := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image W.active (fun j => V.coord j / W.coord j)
    (active_nonempty hw)
  let t := V.coord i / W.coord i
  have hp : 0 < t := div_pos (mem_active.mp (hs hi)) (mem_active.mp hi)
  have hn (j) : 0 ≤ (V.sub W t).coord j := by
    rw [sub_coord,sub_nonneg]
    rcases lt_or_ge 0 (W.coord j) with hh|hh
    · exact (le_div_iff₀ hh).mp (hmin j (mem_active.mpr hh))
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le hh).trans (coord_nn hv j)
  refine ⟨t,hp,⟨fun j => hn (false,j),fun j => hn (true,j)⟩,card_lt_card ?_⟩
  constructor
  · intro j hj
    by_contra hh
    have hv0 := le_of_not_gt (fun hp => hh (mem_active.mpr hp))
    have hz := mem_active.mp hj
    rw [sub_coord] at hz
    have hwj := coord_nn hf j
    exact hz.not_ge (sub_nonpos.mpr (hv0.trans (mul_nonneg hp.le hwj)))
  · intro hh
    have he := mem_active.mp (hh (hs hi))
    rw [sub_coord,show t*W.coord i = V.coord i from div_mul_cancel₀ _ (mem_active.mp hi).ne',
      sub_self] at he
    exact lt_irrefl _ he
end Ray

end
end Leech24.Cycles
