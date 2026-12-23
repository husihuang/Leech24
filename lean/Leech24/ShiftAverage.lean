import Leech24.ExpectedQuart
import Leech24.CycleCharge

/-!
# Site and neighbor expectations at every position on the cycle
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

theorem Checks.shift (h : Checks n T) (b : OB) (hd : ∑ i, d i = 0)
    (hy : GramOf Y (castMat Cycles.edge)) (hq : ∀ i, q (Y i) = 2)
    (s : Sample) (F : Quart) (l : Fin n) :
    av (fun g => F.atSite (observe s (fun j => readings b d Y g (l+j)))) =
      expected ((T s).toData (s.den n)) F d := by
  have he : GramOf (fun i => Y (l+i)) (castMat Cycles.edge) := by
    intro i j
    rw [hy,castMat,shift_edge]
    rfl
  exact h.obs b hd he (fun i => hq (l+i)) s F

theorem Checks.site (h : Checks n T) (b : OB) (hd : ∑ i, d i = 0)
    (hy : GramOf Y (castMat Cycles.edge)) (hq : ∀ i, q (Y i) = 2)
    (F : Quart) (l : Fin n) :
    av (fun g => F.atSite (readings b d Y g l)) =
      expected ((T .one).toData (Sample.den n .one)) F d := by
  simpa only [observe_one,add_zero] using h.shift b hd hy hq .one F l

theorem Checks.adjacent (h : Checks n T) (b : OB) (hd : ∑ i, d i = 0)
    (hy : GramOf Y (castMat Cycles.edge)) (hq : ∀ i, q (Y i) = 2)
    (F : Quart) (l : Fin n) :
    av (fun g => F.atSite (blend (readings b d Y g) l)) =
      expected ((T .near).toData (Sample.den n .near)) F d := by
  simpa only [shift_near] using h.shift b hd hy hq .near F l

end
end Leech24.Symmetry
