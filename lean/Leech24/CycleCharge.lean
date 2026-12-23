import Leech24.SquareCertificate
import Leech24.AdjacentMeans
import Leech24.SupportProof

/-!
# Three quartics and a row of the dual certificate
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

variable {v : Turn n} {u : Fin n → ℤ}

structure Form where
  P : Quart
  Q : Quart
  R : Quart
  threshold : ℤ

def Form.raw (F : Form) (d : Fin n → ℝ) :=
  (n:ℝ)*F.P.atSite (mean d) + ∑ i, (F.Q.atSite (d i) + F.R.atSite (blend d i))

def Form.score (F : Form) (d : Fin n → ℝ) := F.raw d / ((n:ℝ)*15600000)
def Form.level (F : Form) := (F.threshold:ℝ)/15600000

theorem Form.normalize (F : Form) (d : Fin n → ℝ) :
    F.raw d = (n:ℝ)*15600000*F.score d := by
  rw [score,mul_div_cancel₀ _ (mul_pos (len_pos n) (by norm_num)).ne']

theorem Form.invariant (F : Form) (d : Fin n → ℝ) (v : Turn n) :
    F.score (d ∘ turn v) = F.score d := by
  have he : mean (d ∘ turn v) = mean d := by
    simp only [mean,Function.comp_apply,turn_sum]
  rw [score,score,raw,raw,he]
  simp only [Function.comp_apply,blend_turn]
  rw [turn_sum v (fun i => F.Q.atSite (d i) + F.R.atSite (blend d i))]

structure Mask (n : ℕ) where
  base : FloorCert
  site : Fin n → FloorCert
  adj : Fin n → FloorCert

def Mask.low (M : Mask n) := (n:ℤ)*M.base.low + ∑ i, ((M.site i).low + (M.adj i).low)

def Mask.Valid (M : Mask n) (F : Form) (z : Fin n → ℤ) (s : Bool) :=
  Test F.P M.base s ∧
  (∀ i, Test F.Q (M.site i) false ∧ Test F.R (M.adj i) false ∧
    52*((M.site i).slope+M.base.slope) + blendZ (fun j => (M.adj j).slope) i =
      52*1300000*z i) ∧
  (n:ℤ)*(if s then F.threshold else 0) < M.low

instance (M : Mask n) (F : Form) (z : Fin n → ℤ) (s : Bool) : Decidable (M.Valid F z s) := by
  unfold Mask.Valid; infer_instance

theorem Mask.Valid.slope {M : Mask n} {F : Form} {z : Fin n → ℤ} {s : Bool}
    (h : M.Valid F z s) (i : Fin n) :
    ((M.site i).slope:ℝ)+M.base.slope + blend (fun j => ((M.adj j).slope:ℝ)) i = 1300000*z i := by
  have he := (h.2.1 i).2.2
  have hc := congrArg ((↑) : ℤ → ℝ) he
  push_cast at hc
  rw [blend_cast] at hc
  linarith only [hc]

end
end Leech24.Cycles
