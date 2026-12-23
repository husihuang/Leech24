import Leech24.AllClasses
import Leech24.DualSlices

/-!
# Existence of a farthest point and its active offsets
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

open Voronoi
variable {C : BCode} {h : Golay C} {p x y z : Space} {r : ℝ}

theorem cell_upper (h : Golay C) (hp : p ∈ cell h.lattice) : q p ≤ 24 := by
  have hh (x) (hx : x ∈ sphere h 4) : ⟪x,p⟫^2 ≤ 4 := by
    obtain ⟨hx,hq⟩ := mem_sphere.mp hx
    have hu := hp x hx
    have hl := hp _ (h.lattice.neg_mem hx)
    rw [inner_neg_right,q_neg] at hl
    rw [real_inner_comm]
    nlinarith
  have ht := Finset.sum_le_sum hh
  rw [← powSum,(even_moments h p).1,Finset.sum_const,first_card,nsmul_eq_mul] at ht
  norm_num at ht; linarith

theorem worst_point (h : Golay C) :
    ∃ p, p ∈ cell h.lattice ∧ CoversSq (h.lattice : Set Space) (q p) := by
  have hc : IsCompact (cell h.lattice) := by
    apply (isCompact_closedBall (0:Space) (Real.sqrt 24)).of_isClosed_subset (cell_closed _)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (cell_upper h hx)
  have hz : (0:Space) ∈ cell h.lattice := by
    intro x _
    rw [inner_zero_left,mul_zero]
    exact q_nonneg x
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn ⟨0,hz⟩ continuous_q.continuousOn
  refine ⟨p,hp,fun x => ?_⟩
  obtain ⟨v,hv,hh⟩ := nearest h.lattice x
  exact ⟨_,hv,hm hh⟩

def offsets (L : Submodule ℤ Space) (p : Space) := {v : Space | p-v ∈ L}
def contacts (L : Submodule ℤ Space) (p : Space) := {v ∈ offsets L p | q v = q p}

variable {L : Submodule ℤ Space}

theorem contacts_mem : x ∈ contacts L p ↔ p-x ∈ L ∧ q x = q p := Iff.rfl

theorem offset_cover (p : Space) (hc : CoversSq (L : Set Space) r) :
    CoversSq (offsets L p) r := by
  intro x
  obtain ⟨v,hv,ht⟩ := hc (p-x)
  exact ⟨p-v,show p-(p-v) ∈ L by rwa [sub_sub_cancel],by
    rw [q_sub_comm,sub_right_comm]; exact ht⟩

theorem offset_min (hp : p ∈ cell L) (hx : x ∈ offsets L p) : q p ≤ q x := by
  simpa only [sub_sub_cancel] using (near_iff.mp hp) (p-x) hx

theorem offset_finite [DiscreteTopology L] (p : Space) : FiniteBalls (offsets L p) := by
  intro R
  refine ((finite_balls L (2*(q p+R))).image (fun x => p-x)).subset ?_
  rintro v ⟨hv,hq⟩
  exact ⟨p-v,⟨hv,by linarith [q_parallelogram p v,q_nonneg (p+v)]⟩,sub_sub_cancel p v⟩

theorem contact_step [DiscreteTopology L] (hp : p ∈ cell L)
    (hc : CoversSq (L : Set Space) (q p)) (x : Space) :
    ∃ z ∈ contacts L p, ⟪z,x⟫ ≤ 0 := by
  by_cases hn : x = 0
  · exact ⟨p,⟨show p-p ∈ L by simp,rfl⟩,by simp [hn]⟩
  obtain ⟨v,hv,hr,he⟩ := active_positive (offset_finite (L := L) p)
    (offset_cover p hc) (fun _ hx => offset_min hp hx) (neg_ne_zero.mpr hn)
  rw [inner_neg_right] at he
  exact ⟨v,⟨hv,hr⟩,by linarith⟩

end
end Leech24.Cover
