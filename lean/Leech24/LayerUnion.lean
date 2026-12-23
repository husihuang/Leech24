import Leech24.LayerTable
import Leech24.LayerSeparation

/-!
# Capacity bounds for the disjoint union of lifts over the entire code
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure OddData (N : Submodule ℤ Space) (F : Space →ₗ[ℝ] V)
    (p : ℤ) (g : Space) (r : ZVec) : Prop where
  small : Small p
  mem : g ∈ N
  order : OrderGrid g p
  num : p • g = iv r
  even : 2 ∣ tot r
  grid : ExactGrid N
  dist : DistanceEight N
  orth : SelfOrth N
  min : MinSq (N : Set Space) (8/7)
  large : LargeImage N F
  control : LayerControl F

variable {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {p k : ℤ}
  {g : Space} {r : ZVec} {s : ℕ}

abbrev AllLifts (N : Submodule ℤ Space) (p k : ℤ) (r : ZVec) (s : ℕ) :=
  Σ c : code N, ↥(allowed p k r c s)

def toPoint (i : AllLifts N p k r s) := divide p i.2.val

theorem OddData.to_fiber (h : OddData N F p g r) (hu : s ≤ cutoff p)
    (i : AllLifts N p k r s) : fiber g k i.1 (toPoint i) :=
  (h.grid.criterion h.small.odd h.mem h.num h.even k i.1 i.2.val).mpr
    ((allowed_mem h.small hu).mp i.2.property).1

theorem OddData.point_inj (h : OddData N F p g r) (hu : s ≤ cutoff p) :
    Function.Injective (toPoint (N := N) (k := k) (r := r) (s := s) (p := p)) := by
  rintro ⟨c,a⟩ ⟨d,b⟩ he
  have hv := h.to_fiber hu (k := k) ⟨c,a⟩
  rw [he] at hv
  have hcd : c = d := fiber_word hv (h.to_fiber hu (k := k) ⟨d,b⟩)
  subst d
  rw [show a = b from Subtype.ext (divide_inj h.small.odd he)]

theorem toPoint_norm (hp : Small p) (hu : s ≤ cutoff p)
    (i : AllLifts N p k r s) : q (toPoint i) = (squaredLength p s : ℝ) := by
  have he := energy_eq hp.odd i.2.val
  rw [((allowed_mem hp hu).mp i.2.property).2,level,mul_comm] at he
  unfold toPoint squaredLength
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_intCast]
  exact (eq_div_iff (pow_ne_zero 2 (odd_ne hp.odd))).mpr he

theorem OddData.feasible (h : OddData N F p g r) (hl : 1 ≤ k) (hk : 2*k < p)
    (hu : s ≤ cutoff p) (i : AllLifts N p k r s) :
    firstLayer p ≤ s ∧ 2 ∣ s ∧ 0 < (squaredLength p s : ℝ) ∧
      (squaredLength p s : ℝ) < 9/5 := by
  have hi := h.to_fiber hu i
  have hm := h.min _ hi.1 (fiber_nonzero h.grid h.small h.order hl hk hi)
  have ha := (allowed_mem h.small hu).mp i.2.property
  have he := coord_square h.small.odd ha.1.1
  rw [← energy_int,ha.2] at he
  have hw := h.grid.even_wt i.1.property
  rw [← toPoint_norm h.small hu i]
  refine ⟨?_,by omega,by linarith,(cutoff_iff h.small _).mpr (ha.2.le.trans hu)⟩
  rw [toPoint_norm h.small hu i] at hm
  rcases h.small with hh|hh <;> rw [hh] at hm ⊢ <;>
    norm_num [squaredLength,firstLayer] at hm ⊢
  · have h₁ : 41 < (s:ℝ) := by linarith
    norm_cast at h₁
  · exact_mod_cast (show (224:ℝ) ≤ s by linarith)

theorem OddData.capacity (h : OddData N F p g r) (hl : 1 ≤ k) (hk : 2*k < p)
    (hu : s ≤ cutoff p) :
    ∑ c : code N, (allowed p k r c s).card ≤ layerLimit p s := by
  suffices ht : Fintype.card (AllLifts N p k r s) ≤ layerLimit p s by
    simpa only [AllLifts,Fintype.card_sigma,Fintype.card_coe] using ht
  cases isEmpty_or_nonempty (AllLifts N p k r s) with
  | inl h₀ => simp
  | inr h₁ =>
    obtain ⟨ha,hb,hc,hd⟩ := h.feasible hl hk hu h₁.some
    refine layer_capacity h.control hc hd (layer_prices h.small ha hu hb)
      toPoint (toPoint_norm h.small hu) (fun i => ?_) (fun i j hij => ?_)
    · have hi := h.to_fiber hu i
      exact h.large _ hi.1 (fiber_nonzero h.grid h.small h.order hl hk hi)
    · have hh := equation_B2 h.grid h.dist h.orth h.min h.small h.order hl hk
        (h.to_fiber hu i) (h.to_fiber hu j) (h.point_inj hu |>.ne hij)
        ((toPoint_norm h.small hu i).trans (toPoint_norm h.small hu j).symm)
      rw [toPoint_norm h.small hu i] at hh
      exact hh

end
end Leech24.Frame
