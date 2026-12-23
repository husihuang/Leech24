import Leech24.SlopeLookup

/-!
# The strict local one-twelfth bound for every normalized packing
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

theorem slope_sq (K : ℝ) (hh : K < 34.4) :
    106 + 34.6*K < 144 * slope K ^ 2 := by
  have ht : 106 + 34.6*K < 144*(6*slope K - 9) := by
    unfold slope c₀
    linarith only [hh]
  linarith only [ht,sq_nonneg (slope K-3)]

theorem ratio_gap (S : Strain P) :
    ∃ i, distortion P / 12 < S.μ*slope (S.δ i) := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image S.δ univ_nonempty
  obtain ⟨ha,hb⟩ := top_bound S (i := i) (fun j => hi j (mem_univ _))
  have hp : 0 < slope (S.δ i) := by unfold slope c₀; linarith only [ha]
  refine ⟨i,?_⟩
  apply below_sq (mul_pos S.pos hp).le
  rw [div_pow,distortion_formula S,mul_pow S.μ]
  linarith only [mul_lt_mul_of_pos_left
    (hb.trans_lt (slope_sq _ (S.below i))) (pow_pos S.pos 2)]

theorem full_local (hm : PackingMap P) (hn : distortion P ≠ 0) (hs : LocalRange P)
    (hc : CoversSq (P '' (Standard.Λ : Set Space)) R) :
    2 + distortion P / 12 < R := by
  obtain ⟨S⟩ := strain_exists hm
    ((trace_alternative hm).resolve_left fun ho => hn ((distortion_zero P).mpr ho))
  obtain ⟨i,hi⟩ := ratio_gap S
  exact (add_lt_add_left hi _).trans_le (slope_estimate S hs hc i)

theorem eq_F6 (hm : PackingMap P) (hn : distortion P ≠ 0)
    (hs : anisotropy P ≤ lambda P / 175)
    (hc : CoversSq (P '' (Standard.Λ : Set Space)) R) :
    2 + distortion P / 12 < R :=
  full_local hm hn (local_range hs) hc

end
end Leech24.Simplex
