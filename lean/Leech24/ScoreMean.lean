import Leech24.ShiftAverage
import Leech24.AveragedObstruction

/-!
# The expected total charge, without an independence assumption
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

open Cycles
variable [NeZero n] {f : Fin n → ℝ} {e : Fin n}

variable {T : Sample → Triplet} {Y : Fin n → Space}

def componentMean (n : ℕ) (T : Sample → Triplet) (F : Form) (d : Ax → ℝ) :=
  (expected ((T .all).toData (Sample.den n .all)) F.P d +
    (expected ((T .one).toData (Sample.den n .one)) F.Q d +
    expected ((T .near).toData (Sample.den n .near)) F.R d)) / 15600000

def theory (m n : ℕ) (T : Sample → Triplet) (F : Form) (d : Ax → ℝ) :=
  (m:ℝ) * componentMean n T F d

theorem Checks.score (h : Checks n T) (b : OB) (hd : ∑ i, d i = 0)
    (hy : GramOf Y (castMat Cycles.edge)) (hq : ∀ i, q (Y i) = 2)
    (F : Form) :
    av (fun g => F.score (readings b d Y g)) = componentMean n T F d := by
  have hp := h.obs b hd hy hq .all F.P
  simp only [observe_mean] at hp
  simp only [Form.score,Form.raw,av_div,av_add,av_mul,hp]
  rw [av_sum univ (fun g i => F.Q.atSite (readings b d Y g i) +
    F.R.atSite (blend (readings b d Y g) i))]
  simp only [av_add,h.site b hd hy hq,h.adjacent b hd hy hq,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,componentMean]
  rw [← mul_add,mul_div_mul_left _ _ (len_pos n).ne']

theorem Checks.charge {m : ℕ} {U : Space ≃L[ℝ] Space} (h : Checks n T)
    (S : Strain U) (A : Hole Standard.Λ (Fin m) (Fin n)) (hg : IsGram A.y) (F : Form) :
    av (fun g => totalCharge F S (transport A g)) = theory m n T F S.δ := by
  have hs (a : Fin m) : av (fun g => F.score (loss S (transport A g) a)) =
      componentMean n T F S.δ := by
    have hy : GramOf (A.y a) (castMat Cycles.edge) := by
      intro i j
      rw [hg,gram,if_pos rfl]
      rfl
    exact h.score S.basis S.sum_zero hy (A.radius a) F
  rw [show (fun g => totalCharge F S (transport A g)) =
    (fun g => ∑ a, F.score (loss S (transport A g) a)) from rfl,
    av_sum univ (fun g a => F.score (loss S (transport A g) a))]
  simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,theory]

end
end Leech24.Symmetry
