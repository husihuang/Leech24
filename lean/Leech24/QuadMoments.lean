import Leech24.SpectralInsertion

/-!
# The scalar moments and the mixed sixth-order numerator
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

theorem mixed_zero (b : OB) (d r : Ax → ℝ) :
    mixedQ b d r 0 = (∑ i, r i) / 24 := by simp [mixedQ,avg_quad]

theorem single_first (b : OB) (d : Ax → ℝ) :
    momentQ b d 1 = (∑ i, d i) / 24 := by simp [momentQ,avg_quad]

theorem mixed_self (b : OB) (d : Ax → ℝ) (k : ℕ) :
    mixedQ b d d k = momentQ b d (k+1) := by simp only [mixedQ,momentQ,pow_succ']

theorem mixed_first (b : OB) (d r : Ax → ℝ) :
    mixedQ b d r 1 = ((∑ i, r i)*(∑ i, d i) + 2 * ∑ i, r i*d i)/(24*26) := by
  have he := mixed_step b d r (show 1 ≤ 4 by decide)
  norm_num only [Nat.cast_one,Nat.sub_self,single_first,mixed_zero] at he
  linarith only [he]

theorem single_second (b : OB) (d : Ax → ℝ) :
    momentQ b d 2 = ((∑ i, d i)^2 + 2 * specPow d 2)/(24*26) := by
  have hh := mixed_first b d d
  rw [mixed_self] at hh
  simpa only [specPow,sq] using hh

def m₂ (d : Ax → ℝ) := 2 * specPow d 2 / (24*26)
def m₃ (d : Ax → ℝ) := 8 * specPow d 3 / (24*26*28)
def m₄ (d : Ax → ℝ) := (12 * specPow d 2 ^ 2 + 48 * specPow d 4)/(24*26*28*30)
def m₂₂ (d : Ax → ℝ) := (specPow d 2 ^ 2 + 2 * specPow d 4)/(24*26)
def m₂₁ (d : Ax → ℝ) := (2 * specPow d 2 ^ 2 + 8 * specPow d 4)/(24*26*28)

theorem square_second (b : OB) (d : Ax → ℝ) :
    momentQ b (fun i => d i^2) 2 = m₂₂ d := by
  rw [single_second,m₂₂]
  simp only [specPow,← pow_mul]

theorem centered_second (b : OB) (hd : ∑ i, d i = 0) : momentQ b d 2 = m₂ d := by
  simp [single_second,hd,m₂]

theorem centered_third (b : OB) (hd : ∑ i, d i = 0) : momentQ b d 3 = m₃ d := by
  have he := mixed_step b d d (show 2 ≤ 4 by decide)
  rw [mixed_self,hd,show (2-1:ℕ) = 1 by rfl,mixed_first,hd] at he
  have hx : (∑ i, d i * d i * d i) = specPow d 3 := sum_congr rfl fun _ _ => by ring
  rw [hx] at he
  norm_num at he
  unfold m₃
  linarith only [he]

theorem centered_mixed (b : OB) (hd : ∑ i, d i = 0) :
    mixedQ b d (fun i => d i^2) 2 = m₂₁ d := by
  have he := mixed_step b d (fun i => d i^2) (show 2 ≤ 4 by decide)
  rw [centered_second b hd,show (2-1:ℕ) = 1 by rfl,mixed_first,hd] at he
  have hx : (∑ i, d i ^ 2 * d i * d i) = specPow d 4 := sum_congr rfl fun _ _ => by ring
  rw [hx,show (∑ i, d i ^ 2) = specPow d 2 from rfl,m₂] at he
  norm_num at he
  unfold m₂₁
  linarith only [he]

theorem centered_fourth (b : OB) (hd : ∑ i, d i = 0) : momentQ b d 4 = m₄ d := by
  have he := mixed_step b d d (show 3 ≤ 4 by decide)
  rw [mixed_self,hd,show (3-1:ℕ) = 2 by rfl,show (fun i => d i * d i) =
    (fun i => d i^2) from funext fun i => (sq _).symm,centered_mixed b hd,m₂₁] at he
  norm_num at he
  unfold m₄
  linarith only [he]

end
end Leech24.Symmetry
