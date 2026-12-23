import Leech24.AlignedImages

/-!
# The second-moment tensor of the aligned 25-cycles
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

def diagonal (i : Ax) := E fun x => x i ^ 2

theorem off_zero (h : i ≠ j) : E (fun x => x i*x j) = 0 := by
  obtain ⟨g,hg,he⟩ := negate_pair h
  have hh := E_inv hg (fun x => x i*x j)
  have hn (x : Space) : g.val x i*g.val x j = (-1:ℝ)*(x i*x j) := by
    rw [he,neg_one_mul]
  simp only [hn,E_mul] at hh
  linarith only [hh]

theorem diag_eq (hi : i ≠ 0) (hj : j ≠ 0) : diagonal i = diagonal j := by
  obtain ⟨g,hg,he⟩ := fix_move hi hj
  simpa only [diagonal,he] using E_inv hg (fun x => x j ^ 2)

theorem proj_zero (hg : g ∈ aligned) (k : Fin 25) :
    g.val (Y k) 0 = ⟪Y k,(sqrt 8)⁻¹ • marked⟫ := by
  rw [← g.val.inner_map_map,map_smul,aligned_iff.mp hg,target,
    inv_smul_smul₀ (by positivity),coord_right]

theorem first_moment : diagonal 0 = mass*(92/625) := by
  unfold diagonal E
  have he (g : Aut) (hg : g ∈ aligned) :
      sample (fun x => x 0 ^ 2) g = 92/625 := by
    simpa only [sample,proj_zero hg] using eq_F8.2.2
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  rfl

theorem diag_sum : (∑ i, diagonal i) = mass*2 := by
  unfold diagonal
  rw [← E_sum]
  simp only [E, sample,← q_coord,iso_q,Yq]
  change E (fun _ => 2) = _
  exact E_const _

def c₀ : ℝ := 24/23 * (92/625 - 1/12)
def rest : ℝ := (2-92/625)/23

theorem diagonal_eq (i : Ax) : diagonal i =
    mass * rest + if i = 0 then mass*c₀ else 0 := by
  have hs := diag_sum
  rw [Fin.sum_univ_succ] at hs
  have hh (k : Fin 23) : diagonal k.succ = diagonal 1 :=
    diag_eq (Fin.succ_ne_zero _) (by decide)
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,first_moment] at hs
  push_cast at hs
  unfold rest c₀
  by_cases hi : i = 0
  · rw [if_pos hi,hi,first_moment]; ring
  rw [if_neg hi,diag_eq hi (show (1:Ax) ≠ 0 by decide)]
  linarith only [hs]

end
end Leech24.Simplex
