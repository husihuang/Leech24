import Leech24.NearbyEight
import Leech24.StandardRadius
import Leech24.TraceRank

/-!
# The covering angle of the norm-eight directions, including the equality case
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {m j₀ : ℕ} {u : Space}

theorem good_eight (hv : q v = 1) : GoodEight v := by
  obtain ⟨w,hw,hq⟩ := standard_covers ((2:ℝ) • v)
  rw [q_sub,q_smul,hv,real_inner_smul_left] at hq
  have hl := standard_min w hw (by
    intro he
    rw [he,inner_zero_right,q_zero] at hq
    norm_num at hq)
  have hi := inner_sq_le v w
  rw [hv] at hi
  have hu : q w < 12 := by linarith [sq_nonneg (⟪v,w⟫-7/2)]
  obtain ⟨k,hk⟩ := standard_even w hw
  have kl : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith)
  have ku : k < 6 := by exact_mod_cast (show (k:ℝ) < 6 by linarith)
  interval_cases k <;> norm_num at hk
  · exact add_to_four hv hw hk (by linarith)
  · exact subtract_six hv hw hk (by linarith)
  · exact ⟨w,hw,hk,by linarith,fun he => by exfalso; linarith⟩
  exact subtract_ten hv hw hk (by linarith)

theorem directions (hv : q v = 1) : ∃ u ∈ Standard.Λ, q u = 8 ∧ 2 ≤ ⟪v,u⟫ := by
  obtain ⟨u,hu,hq,hh,_⟩ := good_eight hv
  exact ⟨u,hu,hq,hh⟩

theorem directions_eq (hv : q v = 1) :
    (∀ u ∈ Standard.Λ, q u = 8 → ⟪v,u⟫ ≤ 2) ↔ (2:ℝ) • v ∈ shell4 := by
  constructor
  · intro hp
    obtain ⟨u,hu,hq,_,hh⟩ := good_eight hv
    exact mem_sphere.mpr ⟨hh (hp u hu hq),by rw [q_smul,hv]; norm_num⟩
  intro hp u hu hq
  obtain ⟨hw,h4⟩ := mem_sphere.mp hp
  have hh := standard_min _ (Standard.Λ.sub_mem hw hu) (by
    intro he; rw [sub_eq_zero.mp he,hq] at h4; norm_num at h4)
  rw [q_sub,real_inner_smul_left,h4,hq] at hh
  linarith

end
end Leech24.Rigidity
