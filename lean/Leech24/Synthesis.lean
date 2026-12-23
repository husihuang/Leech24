import Leech24.ParityFrame
import Leech24.FrameEntries

/-!
# Synthesis map and the lower bound from the sign constraints
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

def synth (f : Ax → Space) : Space →ₗ[ℝ] Space where
  toFun x := ∑ i, x i • f i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul,Finset.smul_sum]

theorem synth_apply (f : Ax → Space) (x : Space) :
    synth f x = ∑ i, x i • f i := rfl

@[simp] theorem synth_basis (f : Ax → Space) (i : Ax) :
    synth f (basisVec i) = f i := by
  rw [synth_apply]
  simp [basis_at,ite_smul]

theorem Prepared.width (a : Prepared f t s) (i : Ax) : 0 ≤ t i+s := by
  by_cases hi : i = 0
  · rw [hi,a.first,neg_add_cancel]
  linarith [a.pos,a.lower i hi]

theorem Prepared.dev (a : Prepared f t s) : devDiag (synth f) = t := by
  funext i
  rw [devDiag,synth_basis,a.norm]
  ring

def total (x : Space) := ∑ i, |x i|
def signedTotal (t : Ax → ℝ) (x : Space) := ∑ i, t i * |x i|

theorem Prepared.project (a : Prepared f t s) (x : Space) :
    signedTotal t x * total x ≤ q (synth f x) := by
  let ε (i : Ax) : ℝ := if 0 ≤ x i then 1 else -1
  have hε (i : Ax) : |ε i| = 1 := by unfold ε; split <;> norm_num
  have hh (i : Ax) : x i * ε i = |x i| := by
    unfold ε
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  obtain ⟨p,hp,he⟩ := a.signs ε hε
  have ha : 2*⟪synth f x,p⟫ = signedTotal t x + s*total x := by
    rw [synth_apply,sum_inner,Finset.mul_sum,signedTotal,total,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,real_inner_comm p (f i),mul_left_comm,he,← mul_assoc,hh]
    ring
  have hb := q_nonneg (synth f x - total x • p)
  rw [q_sub,q_smul,real_inner_smul_right] at hb
  linarith only [hb,congrArg (fun z : ℝ => total x*z) ha,
    mul_le_mul_of_nonneg_left hp (sq_nonneg (total x))]

end
end Leech24.Extraction
