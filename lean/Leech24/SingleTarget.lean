import Leech24.IntrusionWeights

/-!
# A uniform one-point counterexample to truncation, equations (F16) and (F17)
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

open Packing

theorem isolate (hx : Level H x k) (hu : 7*k ≤ 2*n) :
    let s := param n k
    ∃ P : Space ≃L[ℝ] Space, OneAxis P x s ∧
      packingRadius (Stability.deform P) = 1 ∧
      traceH P.toLinearMap = total s ∧ 0 < total s ∧ total s ≤ 705/1024 ∧
      pull P (shift P x s) = tilt s • x ∧
      distanceSq P (shift P x s) x = targetSq s ∧ targetSq s < 2 ∧
      (∀ y, H.center+y ∈ Standard.Λ → y ≠ x →
        2+4*s^4 ≤ distanceSq P (shift P x s) y - q (shift P x s)) := by
  have hk := hx.positive
  have hs := param_small hk hu
  obtain ⟨P,h⟩ := one_axis hs (param_length hx)
  exact ⟨P,h,h.packing hx (by omega),h.trace,hs.trace_bounds.1,hs.trace_bounds.2.1,
    h.pull_shift,h.site,hs.target,(h.eq_F17 hx.1.1).2⟩

theorem breaking_the_budget (hf : Family r n) (hg : IsGram H.y)
    (hx : Level H x k) (hu : 7*k ≤ 2*n) :
    ∃ (P : Space ≃L[ℝ] Space) (S : Strain P) (w : Fin r → Fin n → ℝ) (d : Space),
      packingRadius (Stability.deform P) = 1 ∧ traceH P.toLinearMap < 0.735 ∧
      Normalized w ∧ (∀ y, 2*⟪P y,d⟫ = S.μ*H.response w y) ∧
      (∀ a i, lap (w a) i < loss S H a i) ∧
      (∀ c, 0 ≤ c → (∀ y, (1-c*S.μ)*q y ≤ q (P y)) → Hole.budget n S.μ c < Hole.cost w) ∧
      distanceSq P d x < 2 ∧
      ∀ y, H.center+y ∈ Standard.Λ → y ≠ x → 2 < distanceSq P d y := by
  obtain ⟨P,h,hp,ht,hl,_,_,_,_,ho⟩ := isolate hx hu
  obtain ⟨S⟩ := strain_exists (h.packs hx.1.1) (ht.symm ▸ hl)
  obtain ⟨w,hw,he,hn,hb⟩ := h.strict_weights hx.1 hf hg S
  refine ⟨P,S,w,shift P x (param n k),hp,ht.trans_lt h.small.trace_bounds.2.2,hw,he,hn,hb,
    h.enters,fun y hy hn => ?_⟩
  linarith only [ho y hy hn,q_nonneg (shift P x (param n k)),pow_pos h.small.pos 4]

end
end Leech24.Intrusion
