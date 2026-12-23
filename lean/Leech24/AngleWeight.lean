import Leech24.Weight
import Leech24.FiniteRadial
import Leech24.SimplexData

/-!
# The radial edge factor including the diameter weight
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Submodule ℤ E} {u v w : E}

def edgeCost (s : ℝ) :=
  if 4 ≤ s ∧ s ≤ 8 then Real.sqrt (s/2) * (edgeV (s/4-1) ^ (p+1) / edgeU (s/4-1) ^ p)
  else 0

def radialWeight (s : ℝ) := weight s * edgeCost s

def rate : ℝ := 0.650353 / (600*321.1342)

def radialW (s : ℝ) := rate * radialWeight s

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem edgeCost_nonneg (s : ℝ) : 0 ≤ edgeCost s := by
  unfold edgeCost
  split
  next h =>
    obtain ⟨hu,hv,_⟩ := Bernstein.signs_H3 (x := s/4-1) (by linarith [h.1]) (by linarith [h.2])
    have hu' : 0 ≤ edgeU (s/4-1) := by linarith
    have hv' : 0 ≤ edgeV (s/4-1) := by linarith
    exact mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (Real.rpow_nonneg hv' _) (Real.rpow_nonneg hu' _))
  next => exact le_rfl

theorem radial_nonneg (s : ℝ) : 0 ≤ radialWeight s := by
  apply mul_nonneg _ (edgeCost_nonneg _)
  unfold weight
  split_ifs <;> norm_num

theorem cost_eq_F (P : Diagram) (i j : Node) {s : ℝ} (h : s = 4*(1+P.x i j)) :
    edgeCost s = Real.sqrt (s/2) * P.F i j := by
  have hx := P.nonneg i j
  have hl := P.x_le i j
  rw [edgeCost,if_pos (by constructor <;> linarith : 4 ≤ s ∧ s ≤ 8),
    show s/4-1 = P.x i j by linarith]
  rfl

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem weight_vanish (h : 8 < q u) : radialWeight (q u) = 0 := by
  simp [radialWeight,weight,not_lt.mpr h.le,h.ne']

theorem radial_summable (L : Submodule ℤ E) [DiscreteTopology L] :
    Summable fun x : L => radialWeight (q x.val) := by
  let s := (finite_balls L 8).toFinset
  have hs x (hx : x ∈ s) : x ∈ L := ((finite_balls L 8).mem_toFinset.mp hx).1
  have hf x (hx : x ∈ L) (hn : x ∉ s) : radialWeight (q x) = 0 := by
    exact weight_vanish (lt_of_not_ge (fun h => hn ((finite_balls L 8).mem_toFinset.mpr ⟨hx,h⟩)))
  exact (Switch.hasSum_on_finset s (fun x => radialWeight (q x)) hs hf).summable

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem same_radius (hm : MinSq (L : Set E) 4) (hw : w ∈ L) (hs : SameClass L v w)
    (hv : q v ≤ 8) (hu : q w ≤ 8) : q v = q w := by
  by_cases h : v = w
  · rw [h]
  by_cases h' : v = -w
  · rw [h',q_neg]
  linarith [parity_bound hm hw hs h h']

theorem class_cost (hd : finrank ℝ E = 24) (hm : MinSq (L : Set E) 4)
    (hc : CoversSq (L : Set E) 2) (hv : v ∈ L) (hl : 4 ≤ q v) (hu : q v ≤ 8) :
    HasSum (fun x : L => if SameClass L v x.val then radialWeight (q x.val) else 0)
      (2*edgeCost (q v)) := by
  have hn : ¬SameClass L v 0 := by
    intro hh
    have hne : v ≠ 0 := by intro he; rw [he] at hl; norm_num at hl
    linarith [zero_class_bound hm hh hne]
  let g : paritySet L v → L := fun x => ⟨x.val,x.property.1⟩
  have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun x : L => x.val) h)
  rw [← hi.hasSum_iff]
  · refine ((class_sum hd hm hc hv hn).mul_right _).congr_fun fun x => ?_
    change (if SameClass L v x.val then radialWeight (q x.val) else 0) = _
    rw [if_pos x.property.2]
    rcases le_or_gt (q x.val) 8 with h|h
    · rw [radialWeight,same_radius hm x.property.1 x.property.2 hu h]
    · simp [radialWeight,weight,not_lt.mpr h.le,h.ne']
  · intro x hx
    exact if_neg (fun h => hx ⟨⟨x.val,x.property,h⟩,rfl⟩)

end
end Leech24.Angle
