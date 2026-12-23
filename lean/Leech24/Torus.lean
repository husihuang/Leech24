import Leech24.Phase
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Periodization on a product of circles

We use the half-open unit cell and show explicitly that its image
measure is the product Haar probability measure in Mathlib's Fourier
series theorem. The grid has the subtype inherited from its real span.
-/

namespace Leech24.Torus
noncomputable section
open MeasureTheory Set Filter

abbrev grid (ι : Type) [Fintype ι] := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
abbrev Grid (ι : Type) [Fintype ι] := ↥(grid ι)
abbrev box (ι : Type) [Fintype ι] := ZSpan.fundamentalDomain (Pi.basisFun ℝ ι)
abbrev Haar (ι : Type) [Fintype ι] : Measure (UnitAddTorus ι) :=
  Measure.pi (fun _ : ι => AddCircle.haarAddCircle)

variable {ι : Type} [Fintype ι]

theorem grid_mem (x : ι → ℝ) : x ∈ grid ι ↔ ∀ i, ∃ k : ℤ, (k : ℝ) = x i :=
  (Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ x

def castVec (k : ι → ℤ) (i : ι) : ℝ := k i

def toGrid (k : ι → ℤ) : Grid ι :=
  ⟨castVec k, (grid_mem _).mpr fun i => ⟨k i, rfl⟩⟩

def gridEquiv : (ι → ℤ) ≃ Grid ι := by
  refine Equiv.ofBijective toGrid ⟨?_, ?_⟩
  · intro k l he
    funext i
    have hh : (k i : ℝ) = (l i : ℝ) := congrFun (congrArg Subtype.val he) i
    exact_mod_cast hh
  · intro x
    choose k hk using (grid_mem _).mp x.property
    exact ⟨k, Subtype.ext (funext hk)⟩

@[simp] theorem gridEquiv_apply (k : ι → ℤ) :
    ((gridEquiv k : Grid ι) : ι → ℝ) = castVec k := rfl

def pr (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

omit [Fintype ι] in
theorem cont_pr : Continuous (pr (ι := ι)) := by
  exact continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i)

omit [Fintype ι] in
theorem surj_pr : Function.Surjective (pr (ι := ι)) := by
  intro z
  have hh (i : ι) : ∃ y : ℝ, (y : UnitAddCircle) = z i := QuotientAddGroup.mk_surjective _
  choose a ha using hh
  exact ⟨a, funext ha⟩

omit [Fintype ι] in
theorem quot_pr : Topology.IsQuotientMap (pr (ι := ι)) := by
  apply IsOpenMap.isQuotientMap _ cont_pr surj_pr
  exact IsOpenMap.piMap (f := fun _ : ι => ((↑) : ℝ → UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

theorem same_pr (x y : ι → ℝ) : pr x = pr y ↔ x - y ∈ grid ι := by
  rw [grid_mem, funext_iff]
  exact forall_congr' fun i => by
    change (x i : UnitAddCircle) = (y i : UnitAddCircle) ↔
      ∃ k : ℤ, (k : ℝ) = x i - y i
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp

theorem pr_add (x : ι → ℝ) (z : Grid ι) : pr (z.val + x) = pr x := by
  rw [same_pr, add_sub_cancel_right]
  exact z.property

theorem push_one :
    (volume.restrict (Ico (0 : ℝ) 1)).map ((↑) : ℝ → UnitAddCircle) =
      AddCircle.haarAddCircle := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have h := (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle] at h
  simpa using h

theorem push_box : (volume.restrict (box ι)).map pr = Haar ι := by
  rw [box, ZSpan.fundamentalDomain_pi_basisFun]
  change ((Measure.pi fun _ : ι => (volume : Measure ℝ)).restrict _).map _ = _
  rw [Measure.restrict_pi_pi]
  let h : ℝ → UnitAddCircle := ((↑) : ℝ → UnitAddCircle)
  have hh : (volume.restrict (Ico (0 : ℝ) 1)).map h = AddCircle.haarAddCircle := push_one
  haveI : ∀ _ : ι, SigmaFinite ((volume.restrict (Ico (0 : ℝ) 1)).map h) :=
    fun _ => by rw [hh]; infer_instance
  exact (Measure.pi_map_pi (μ := fun _ : ι => volume.restrict (Ico (0 : ℝ) 1))
    (f := fun _ : ι => h) (fun _ => AddCircle.measurable_mk'.aemeasurable)).trans
      (by simp only [hh, Haar])

theorem torus_integral {F : UnitAddTorus ι → ℂ} (hF : Continuous F) :
    (∫ z, F z ∂Haar ι) = ∫ x in box ι, F (pr x) := by
  rw [← push_box, integral_map cont_pr.aemeasurable hF.aestronglyMeasurable]

def per (f : (ι → ℝ) → ℂ) (x : ι → ℝ) := ∑' z : Grid ι, f (z.val + x)

theorem per_shift (f : (ι → ℝ) → ℂ) {x y : ι → ℝ} (h : pr x = pr y) :
    per f x = per f y := by
  let z : Grid ι := ⟨x - y, (same_pr x y).mp h⟩
  have he := (Equiv.addRight z).tsum_eq (fun t : Grid ι => f (t.val + y))
  unfold per
  refine Eq.trans (tsum_congr ?_) he
  intro t
  change f (t.val + x) = f ((t.val + (x - y)) + y)
  congr 1
  abel

/-- Locally uniform absolute convergence, stated as a summable majorant. -/
def Majorized (f : (ι → ℝ) → ℂ) :=
  ∀ A : ℝ, 0 ≤ A → ∃ b : Grid ι → ℝ, Summable b ∧
    ∀ z : Grid ι, ∀ x : ι → ℝ, ‖x‖ ≤ A → ‖f (z.val + x)‖ ≤ b z

theorem Majorized.sum {f : (ι → ℝ) → ℂ} (h : Majorized f) (x : ι → ℝ) :
    HasSum (fun z : Grid ι => f (z.val + x)) (per f x) := by
  obtain ⟨_, hb, he⟩ := h ‖x‖ (norm_nonneg _)
  exact (hb.of_norm_bounded fun z => he z x le_rfl).hasSum

theorem Majorized.continuous {f : (ι → ℝ) → ℂ} (h : Majorized f) (hf : Continuous f) :
    Continuous (per f) := by
  rw [continuous_iff_continuousAt]
  intro x
  have ha : ‖x‖ < ‖x‖ + 1 := lt_add_one _
  obtain ⟨b, hb, he⟩ := h _ ((norm_nonneg x).trans ha.le)
  have hc : ContinuousOn (per f) (Metric.closedBall 0 (‖x‖ + 1)) := by
    apply continuousOn_tsum (f := fun z : Grid ι => fun w => f (z.val + w))
      (fun _ => (hf.comp (continuous_const.add continuous_id)).continuousOn) hb
    intro z w hw
    exact he z w (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
  exact hc.continuousAt (Metric.closedBall_mem_nhds_of_mem
    (by simpa only [Metric.mem_ball, dist_zero_right] using ha))

theorem descend {f : (ι → ℝ) → ℂ} (hf : Continuous f) (hm : Majorized f) :
    ∃ F : C(UnitAddTorus ι, ℂ), ∀ x, F (pr x) = per f x := by
  obtain ⟨s, hs⟩ := (surj_pr (ι := ι)).hasRightInverse
  have he : (per f ∘ s) ∘ pr = per f := funext fun x => per_shift f (hs _)
  refine ⟨⟨per f ∘ s, quot_pr.continuous_iff.mpr ?_⟩, fun x => congrFun he x⟩
  rw [he]
  exact hm.continuous hf

end
end Leech24.Torus
