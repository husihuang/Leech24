import Leech24.MixedOrder

/-!
# The ordinary lower bound throughout the quarter-integral coset
-/
namespace Leech24.Mixed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Finset
variable {C : BCode} {O : Finset Ax} {ℓ i j : Ax} {x y : Space} {c d : Word} {z v : ZVec}

def auxiliary (i : Ax) (c : Word) (z : ZVec) := unitZ i + (bits c + (z+z))

theorem double_outer (O : Finset Ax) (i : Ax) (c : Word) (z : ZVec) :
    g O i + (half c + iv z) + (g O i + (half c + iv z)) =
    half (word Oᶜ) + iv (auxiliary i c z) := by
  rw [add_add_add_comm,double_g,double_rep,auxiliary,map_add iv (unitZ i)]
  abel

theorem dot_unit (v : ZVec) (i : Ax) : dot v (unitZ i) = v i := by
  simp [dot,unitZ,Pi.single_apply]

theorem outer_charge (ht : ∃ j ∈ O, z j ≠ 0) :
    1 ≤ dot (bits (word Oᶜ)) z + normNum z := by
  rw [dot,normNum_eq,← sum_add_distrib]
  obtain ⟨i,hi,hz⟩ := ht
  have he : 1 ≤ bits (word Oᶜ) i * z i + (z i)^2 := by
    rw [bit_on,if_neg (by simpa using hi : i ∉ Oᶜ)]
    rcases lt_or_gt_of_ne hz with hp|hp
    · have : z i ≤ -1 := by omega
      nlinarith
    have : 1 ≤ z i := by omega
    nlinarith
  refine he.trans (single_le_sum (f := fun j => bits (word Oᶜ) j * z j + z j ^ 2) ?_ (mem_univ i))
  intro j _
  dsimp only
  rcases bits_cases (word Oᶜ) j with hv|hv
  · rw [hv,zero_mul,zero_add];exact sq_nonneg _
  rw [hv,one_mul]
  rcases le_or_gt 0 (z j) with hp|hp
  · exact add_nonneg hp (sq_nonneg _)
  have : z j ≤ -1 := by omega
  nlinarith

namespace Data

variable (h : Data C O ℓ i)
include h

theorem outside_nonzero (hc : c ∈ C) (z : ZVec) : ∃ j ∈ O, auxiliary i c z j ≠ 0 := by
  have he : dot (bits (word O)) (auxiliary i c z) =
      1 + (meet (word O) c + (dot (bits (word O)) z + dot (bits (word O)) z)) := by
    have hd := dot_unit (bits (word O)) i
    rw [bit_on,if_pos h.outside] at hd
    simp only [dot,auxiliary,Pi.add_apply,mul_add,sum_add_distrib,meet]
    rw [← hd]
    rfl
  by_contra! hbad
  have hz : dot (bits (word O)) (auxiliary i c z) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases hj : j ∈ O
    · rw [hbad j hj,mul_zero]
    rw [bit_on,if_neg hj,zero_mul]
  have hpar := h.orth h.oct hc
  omega

theorem wt_inside : wt (word Oᶜ) = 16 := by
  rw [wt_card,supp_word,h.outsize]
  rfl

theorem outer_min (hy : y ∈ h.Γ) : 5/4 ≤ q (g O i+y) := by
  obtain ⟨c,hc,z,_,rfl⟩ := hy
  have he := norm_rep_formula (word Oᶜ) (auxiliary i c z)
  rw [← double_outer,q_double,h.wt_inside] at he
  have hh : (1:ℝ) ≤ ((dot (bits (word Oᶜ)) (auxiliary i c z) + normNum (auxiliary i c z):ℤ) : ℝ) := by
    exact_mod_cast outer_charge (h.outside_nonzero hc z)
  norm_num at hh he
  linarith only [hh,he]

theorem g_sq : q (g O i) = 5/4 := by
  have hd : dot (bits (word Oᶜ)) (unitZ i) = 0 := by
    rw [dot_unit,bit_on,if_neg (by simpa using h.outside : i ∉ Oᶜ)]
  have hz : normNum (unitZ i) = 1 := by
    rw [normNum,dot_unit]; simp [unitZ]
  have he := norm_rep_formula (word Oᶜ) (unitZ i)
  rw [← double_g,q_double,h.wt_inside,hd,hz] at he
  norm_num at he
  linarith only [he]

theorem ordinary : MinSq (h.N : Set Space) (5/4) := by
  rintro x (hx|⟨y,hy,rfl⟩) hn
  · exact (by norm_num : (5:ℝ)/4 ≤ 2).trans (gamma_min _ _ _ hx hn)
  exact h.outer_min hy

omit h in
instance discrete : DiscreteTopology h.N :=
  discrete_of_min _ (by norm_num : (0:ℝ) < 5/4) h.ordinary

instance full : IsZLattice ℝ h.N :=
  ⟨top_unique (by
    rw [← IsZLattice.span_top (K := ℝ) (L := grid)]
    exact Submodule.span_mono h.exact_grid.sub)⟩


end Data

end
end Leech24.Mixed
