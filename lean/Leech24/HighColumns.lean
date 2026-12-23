import Leech24.FlexibleIndex
import Leech24.ThickShell

/-!
# Scaled columns from a parity class with high minimum
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Voronoi
open Real (sqrt)
variable {L : Submodule ℤ Space} {x y w p : Space} {s : ℝ}
variable {f : Ax → Space} {t : Ax → ℝ}

structure Balanced (f : Ax → Space) (t : Ax → ℝ) : Prop where
  norm : ∀ i, q (f i) = 1+t i
  lower : ∀ i, -0.00001 ≤ t i
  upper : ∀ i, t i ≤ 0.0068
  pair : ∀ i j, i ≠ j → 2*|⟪f i,f j⟫| ≤ t i+t j

theorem high_columns [DiscreteTopology L] (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2.000001) (hw : w ∈ L) (hi : Relaxed.High L w) :
    ∃ f t, Balanced f t ∧ Sourced L f := by
  obtain ⟨a,hs,hp⟩ := Relaxed.thick_family (by simp [Space,Ax]) hc hw hi
  let f : Ax → Space := fun i => (sqrt 2)⁻¹ • (1/2:ℝ) • a i
  let t : Ax → ℝ := fun i => q (a i) / 8 - 1
  refine ⟨f,t,⟨?_,?_,?_,?_⟩,w,hw,?_⟩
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

end
end Leech24.Extraction.Flexible
