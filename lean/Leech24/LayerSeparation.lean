import Leech24.HalfMetric

/-!
# Integral squared distances and both bounds in (B2)
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {p k : ℤ} {g u v : Space}
  {c d : code N} {r : ZVec}

def OrderGrid (g : Space) (p : ℤ) := ∀ a : ℤ, a • g ∈ grid ↔ p ∣ a

theorem OrderGrid.numerator (hg : OrderGrid g p) : ∃ r, p • g = iv r ∧ 2 ∣ tot r :=
  grid_iff.mp ((hg p).mpr (dvd_refl _))

theorem Small.avoid_four (hp : Small p) (hl : 1 ≤ k) (hu : 2*k < p) : ¬p ∣ 4*k := by
  rcases hp with rfl|rfl <;> omega

theorem fiber_double (hN : ExactGrid N) (hx : fiber g k c u) :
    (u+u) - (2*k) • g ∈ grid := by
  obtain ⟨z,hz⟩ := hx.2
  rw [hz,add_assoc (k • g) (half c.val) (iv z),add_add_add_comm,mul_smul,two_smul,add_sub_cancel_left]
  exact hN.coded_double c.property z

theorem fiber_sum_nonzero (hN : ExactGrid N) (hp : Small p) (hg : OrderGrid g p)
    (hl : 1 ≤ k) (hk : 2*k < p) (hu : fiber g k c u) (hv : fiber g k d v) : u+v ≠ 0 := by
  intro he
  have hh := grid.neg_mem (grid.add_mem (fiber_double hN hu) (fiber_double hN hv))
  have ha : -((u+u-(2*k) • g)+(v+v-(2*k) • g)) = (4*k) • g := by
    rw [show 4*k = 2*k+2*k by ring,add_smul,eq_neg_of_add_eq_zero_left he]; abel
  rw [ha] at hh
  exact hp.avoid_four hl hk ((hg _).mp hh)

theorem fiber_nonzero (hN : ExactGrid N) (hp : Small p) (hg : OrderGrid g p)
    (hl : 1 ≤ k) (hk : 2*k < p) (hu : fiber g k c u) : u ≠ 0 := by
  intro h
  exact fiber_sum_nonzero hN hp hg hl hk hu hu (by rw [h,zero_add])

theorem same_layer_integral (hN : ExactGrid N) (hs : SelfOrth N) (hp : Odd p)
    (hr : p • g = iv r) (hu : fiber g k c u) (hv : fiber g k d v) (he : q u = q v) :
    integral (q (u-v)) := by
  have h₁ := equal_layer_mod hp hr hu hv he
  have h₂ := hN.even_wt d.property
  have h₃ := hs _ c.property _ d.property
  have h₄ := wt_add c.val d.val
  obtain ⟨z,hz⟩ := fiber_diff hu hv
  rw [hz]
  exact norm_rep_integer (by omega) z

theorem equation_B2 (hN : ExactGrid N) (hd : DistanceEight N) (hs : SelfOrth N)
    (hm : MinSq (N : Set Space) (8/7)) (hp : Small p) (hg : OrderGrid g p)
    (hl : 1 ≤ k) (hk : 2*k < p) (hu : fiber g k c u) (hv : fiber g k d v)
    (hne : u ≠ v) (he : q u = q v) :
    integral (q (u-v)) ∧ 2 ≤ q (u-v) ∧ q (u-v) ≤ 4*q u-8/7 := by
  obtain ⟨r,hr,_⟩ := hg.numerator
  refine ⟨same_layer_integral hN hs hp.odd hr hu hv he,?_,?_⟩
  · have hn := sub_ne_zero.mpr hne
    have hm' := N.sub_mem hu.1 hv.1
    obtain ⟨z,hz⟩ := fiber_diff hu hv
    rw [hz] at hn hm' ⊢
    exact norm_rep_min hN hd hm' hn
  · have hh := hm _ (N.add_mem hu.1 hv.1) (fiber_sum_nonzero hN hp hg hl hk hu hv)
    linarith [q_parallelogram u v]

end
end Leech24.Frame
