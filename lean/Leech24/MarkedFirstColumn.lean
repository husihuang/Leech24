import Leech24.FlexibleBounds

/-!
# Placing a shortest representative in the first column of (G2)
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}
variable {f : Ax → Space} {t : Ax → ℝ}

theorem thick_minimal [DiscreteTopology L] (hc : CoversSq (L : Set Space) 2.000001)
    (hw : w ∈ L) (hi : Relaxed.High L w)
    (hx : x ∈ paritySet L w) (hm : ∀ v ∈ paritySet L w, q x ≤ q v) :
    ∃ a : Ax → Space, (∀ i, a i ∈ Relaxed.thick L w) ∧
      (∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ -a j) ∧ q (a 0) = q x := by
  obtain ⟨a,hs,hp⟩ := Relaxed.thick_family (by simp [Space,Ax]) hc hw hi
  by_cases hh : ∃ i, q (a i) = q x
  · obtain ⟨i,he⟩ := hh
    let e := Equiv.swap (0:Ax) i
    exact ⟨a ∘ e,fun j => hs _,fun j k h => hp _ _ (e.injective.ne h),by simp [e,he]⟩
  have hl : q x ≤ 8.0544 := (hm _ (hs 0).1).trans (hs 0).2
  have hn (i) : x ≠ a i ∧ x ≠ -a i := by
    constructor
    · exact fun he => hh ⟨i,by rw [he]⟩
    exact fun he => hh ⟨i,by rw [he,q_neg]⟩
  refine ⟨fun i => if i = 0 then x else a i,?_,?_,by simp⟩
  · intro i
    dsimp only
    split
    · exact ⟨hx,hl⟩
    exact hs _
  intro i j hij
  dsimp only
  by_cases ha : i = 0
  · rw [if_pos ha,if_neg (fun he => hij (ha.trans he.symm))]
    exact hn j
  rw [if_neg ha]
  by_cases hb : j = 0
  · rw [if_pos hb]
    exact ⟨(hn i).1.symm,fun he => (hn i).2 (by rw [he,neg_neg])⟩
  rw [if_neg hb]; exact hp i j hij

theorem minimal_columns [DiscreteTopology L] (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001) (hw : w ∈ L) (hi : Relaxed.High L w)
    (hx : x ∈ paritySet L w) (hmin : ∀ v ∈ paritySet L w, q x ≤ q v) :
    ∃ f t, Balanced f t ∧ Sourced L f ∧ t 0 = q x/8 - 1 ∧
    ∀ i, ∃ u ∈ paritySet L w, f i = (sqrt 2)⁻¹ • (1/2:ℝ) • u := by
  obtain ⟨a,hs,hp,hq⟩ := thick_minimal hc hw hi hx hmin
  let f : Ax → Space := fun i => (sqrt 2)⁻¹ • (1/2:ℝ) • a i
  let t : Ax → ℝ := fun i => q (a i) / 8 - 1
  refine ⟨f,t,⟨?_,?_,?_,?_⟩,⟨w,hw,?_⟩,by unfold t; rw [hq],fun i => ⟨a i,(hs i).1,rfl⟩⟩
  · intro i
    unfold f t
    rw [q_smul,q_smul,inv_pow,Real.sq_sqrt (by norm_num)]
    ring
  · intro i; unfold t; linarith only [hi _ (hs i).1]
  · intro i; unfold t; linarith only [(hs i).2]
  · intro i j hij
    obtain ⟨hn,ho⟩ := hp i j hij
    obtain ⟨ha,hb⟩ := parity_two_sided hm (hs j).1.1
      ((hs i).1.2.symm.trans (hs j).1.2) hn ho
    rw [q_sub] at ha; rw [q_add] at hb
    have he : ⟪f i,f j⟫ = ⟪a i,a j⟫ / 8 := by
      unfold f
      rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
        inv_pow,Real.sq_sqrt (by norm_num),real_inner_smul_left,real_inner_smul_right]
      ring
    rw [he]
    unfold t
    rcases le_total 0 (⟪a i,a j⟫ / 8) with h|h
    · rw [abs_of_nonneg h]; linarith only [ha]
    rw [abs_of_nonpos h]; linarith only [hb]
  intro i
  obtain ⟨z,hz,hg⟩ := (hs i).1.2
  unfold f
  rw [smul_inv_smul₀ (by positivity)]
  have hh : a i = w - (z+z) := by rw [← hg]; abel
  rw [hh, show (1/2:ℝ) • (w - (z+z)) + (1/2:ℝ) • w = w-z by module]
  exact L.sub_mem hw hz


theorem eq_G2 [DiscreteTopology L] (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001) (hw : w ∈ L) (hi : Relaxed.High L w)
    (hx : x ∈ paritySet L w) (hmin : ∀ v ∈ paritySet L w, q x ≤ q v)
    (he : q x = 8*(1-s)) :
    ∃ P : Space ≃L[ℝ] Space, devDiag P.toLinearMap 0 = -s ∧
      (∀ i, ∃ u ∈ paritySet L w, P (basisVec i) = (sqrt 2)⁻¹ • (1/2:ℝ) • u) ∧
      (∀ i, |devDiag P.toLinearMap i| ≤ 0.0068) ∧
      (∀ i j, i ≠ j → 2*|err P.toLinearMap (i,j)| ≤
        devDiag P.toLinearMap i + devDiag P.toLinearMap j) ∧
      ‖err P.toLinearMap‖ ≤ 0.1632 ∧ 0 ≤ traceH P.toLinearMap ∧ traceH P.toLinearMap ≤ 0.1632 := by
  obtain ⟨f,t,a,_,h₀,ha⟩ := minimal_columns hm hc hw hi hx hmin
  refine ⟨a.bounds.map,?_,?_,?_,?_,?_,?_,?_⟩
  · change devDiag (synth f) 0 = -s
    rw [a.dev,h₀,he]; ring
  · intro i; rw [a.bounds.map_apply,synth_basis]; exact ha i
  · intro i
    change |devDiag (synth f) i| ≤ _
    rw [a.dev]; exact abs_le.mpr ⟨by linarith only [a.lower i],a.upper i⟩
  · intro i j hij
    change 2*|err (synth f) (i,j)| ≤ devDiag (synth f) i + devDiag (synth f) j
    rw [err_apply,synth_basis,synth_basis,coord_left,basis_at,if_neg hij,sub_zero,a.dev]
    exact a.pair i j hij
  · exact le_of_sq_le_sq a.frob (by norm_num)
  · exact a.trace_pos.trans_eq a.traceH.symm
  exact a.traceH.trans_le a.trace_bound

end
end Leech24.Extraction.Flexible
