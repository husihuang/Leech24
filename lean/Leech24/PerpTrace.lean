import Leech24.PerpMoment

/-!
# Summing the mixed fourth powers over a perpendicular orthonormal basis
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {g : Aut} {H : Bil} {A B C D : ℝ}

theorem unit_axis (u : OB) (i : Ax) : q (u i) = 1 := by rw [q,u.norm_eq_one,one_pow]

theorem axes_orth (u : OB) (h : i ≠ j) : ⟪u i,u j⟫ = 0 := by
  rw [orthonormal_iff_ite.mp u.orthonormal,if_neg h]

theorem perp_const (h : Sym H) (u : OB) (hj : j ≠ i) (hl : l ≠ i) :
    fourthX H (u i) (u l) = fourthX H (u i) (u j) := by
  rw [perp_power h (unit_axis u j) (axes_orth u hj.symm) (axes_orth u hl.symm),
    unit_axis,one_pow,one_mul]

theorem perp_terms (h : Sym H) (u : OB) (hj : j ≠ i) (hl : l ≠ i) (ht : t ≠ i) :
    3*av (fun g => cross H (u i) (u l) g ^2 * cross H (u i) (u t) g ^2) =
      (1 + if t = l then 2 else 0) * fourthX H (u i) (u j) := by
  rw [← perp_const h u hj hl]
  by_cases he : t = l
  · subst t; rw [if_pos rfl,show (1:ℝ)+2=3 by norm_num]
    congr 1
    apply av_congr
    intro g
    ring
  rw [if_neg he,add_zero,one_mul]
  exact perp_pair h (unit_axis u l) (unit_axis u t) (axes_orth u hl.symm)
    (axes_orth u ht.symm) (axes_orth u (Ne.symm he))

def perpSq (H : Bil) (u : OB) (i : Ax) (g : Aut) :=
  ∑ j ∈ univ.erase i, cross H (u i) (u j) g ^ 2

theorem perp_total (h : Sym H) (u : OB) (hj : j ≠ i) :
    3 * av (fun g => perpSq H u i g ^ 2) = 23*25*fourthX H (u i) (u j) := by
  let s := univ.erase i
  have hs : s.card = 23 := by simp [s,card_erase_of_mem,Ax]
  let v (g) (l) := cross H (u i) (u l) g ^2
  have hv (g) : perpSq H u i g ^2 = ∑ l ∈ s, ∑ t ∈ s, v g l * v g t := by
    rw [sq]
    simp only [perpSq,s,v,sum_mul,mul_sum]
    rw [sum_comm]
  rw [av_congr hv,av_sum s (fun g l => ∑ t ∈ s, v g l * v g t),mul_sum]
  have inner (l) (hl : l ∈ s) :
      3*av (fun g => ∑ t ∈ s, v g l * v g t) = 25 * fourthX H (u i) (u j) := by
    rw [av_sum s (fun g t => v g l * v g t),mul_sum]
    rw [sum_congr rfl (g := fun t => (1 + if t=l then (2:ℝ) else 0)*fourthX H (u i) (u j))
      (fun t ht => perp_terms h u hj (mem_erase.mp hl).1 (mem_erase.mp ht).1)]
    rw [← sum_mul,sum_add_distrib,sum_const,hs,sum_ite_eq',if_pos hl]
    norm_num
  rw [sum_congr rfl inner,sum_const,hs,nsmul_eq_mul]
  push_cast; ring

end
end Leech24.Symmetry
