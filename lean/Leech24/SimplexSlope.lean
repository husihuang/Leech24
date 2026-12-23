import Leech24.QuarticLower
import Leech24.NormalizedForm
import Leech24.LocalSlope

/-!
# The local simplex theorem without a minimum-distance assumption
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

open Rigidity ExteriorBounds Stability
variable {H : Hole Standard.Λ (Fin 1) (Fin 25)} {R : ℝ}

variable {f : Aut → ℝ} {r : Ax → ℝ} {a s : ℝ}

theorem positive_orientation (hu : 0 < anisotropy P) :
    ∃ g, 0.0161*anisotropy P < orientation P g := by
  obtain ⟨b,d,hd,hq,h⟩ := normalize hu
  let f := siteValue b d (Symmetry.weight 25 .all) Y
  have he (g) : orientation P g = anisotropy P * f g := by
    have hi (i : Fin 25) :
        q (P (g.val (Y i))) - 2*lambda P = anisotropy P * quad b d (g.val (Y i)) := by
      rw [← h,iso_q,Yq,mul_comm (lambda P)]
    have hf : f g = mean (fun i => quad b d (g.val (Y i))) :=
      observe_mean _
    simp only [hf,orientation_eq,hi,mean,← mul_sum,mul_div_assoc]
  have hb (g) : -0.271 ≤ f g := by
    have hh := (abs_le.mp (orientation_bound g P)).1
    rw [he] at hh
    exact le_of_mul_le_mul_left (by linarith only [hh]) hu
  obtain ⟨g,hg⟩ := succeeds25 (moment25 b hd) hq hb
  exact ⟨g,by rw [he,mul_comm (0.0161:ℝ)]; exact mul_lt_mul_of_pos_left hg hu⟩

theorem base_local (hs : LocalRange P)
    (hc : CoversSq (P '' (Standard.Λ : Set Space)) R) :
    2*lambda P + 0.0161 * anisotropy P ≤ R ∧
    (0 < anisotropy P → 2*lambda P + 0.0161 * anisotropy P < R) := by
  rcases (norm_nonneg (traceless P)).eq_or_lt with he|he
  · change 0 = anisotropy P at he
    have hh := orientation_bound 1 P
    rw [← he,zero_mul,abs_nonpos_iff] at hh
    have hb := covering_bound hs hc 1
    rw [hh] at hb
    rw [← he,mul_zero]
    exact ⟨hb,fun h => False.elim (lt_irrefl _ h)⟩
  obtain ⟨g,hg⟩ := positive_orientation (P := P) he
  have hh := (add_lt_add_left hg _).trans_le (covering_bound hs hc g)
  exact ⟨hh.le,fun _ => hh⟩

theorem eq_F5 (hs : anisotropy P ≤ lambda P / 175)
    (hc : CoversSq (P '' (Standard.Λ : Set Space)) R) :
    2*lambda P + 0.0161 * anisotropy P ≤ R ∧
    (0 < anisotropy P → 2*lambda P + 0.0161 * anisotropy P < R) :=
  base_local (local_range hs) hc

end
end Leech24.Simplex
