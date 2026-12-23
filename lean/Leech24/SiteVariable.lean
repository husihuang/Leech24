import Leech24.WeightedSite

/-!
# The spectral random variable of a weighted component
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

def centered (r : Ax → ℝ) (i : Ax) := r i - 1/12

theorem centered_sum (h : ∑ i, r i = 2) : ∑ i, centered r i = 0 := by
  norm_num [centered,sum_sub_distrib,h,Ax]

def siteValue (b : OB) (d : Ax → ℝ) (a : I → ℝ) (y : I → Space) (g : Aut) :=
  ∑ i, a i * quad b d (g.val (y i))

theorem Resolves.pull (hr : Resolves y₀ a u r) (g : Aut) (x : Space) :
    ∑ j, a j * ⟪g.val (y₀ j),x⟫^2 = ∑ i, r i * ⟪g.val (u i),x⟫^2 := by
  have he (z : Space) : ⟪g.val z,x⟫ = ⟪z,g.val.symm x⟫ := by
    rw [← g.val.symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply]
  simp only [he]
  exact hr.test _

theorem unroll (b : OB) (d : Ax → ℝ) (a : I → ℝ) (y : I → Space) (g : Aut) :
    siteValue b d a y g = ∑ j, d j * ∑ i, a i * ⟪g.val (y i),b j⟫^2 := by
  simp only [siteValue,quad,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl fun i _ => by ring)

theorem Resolves.identity (hr : Resolves y₀ a u r) (b : OB) (hd : ∑ i, d i = 0) :
    siteValue b d a y₀ = stat (diagonals (bil b d) u) (centered r) := by
  funext g
  simp only [stat,evalW,centered,sub_mul,sum_sub_distrib,← mul_sum,
    trace_diagonals,hd,mul_zero,sub_zero]
  simp only [diagonals,valQ_eq]
  change siteValue _ _ _ _ _ = siteValue b d r u g
  rw [unroll,unroll]
  exact sum_congr rfl (fun j _ => congrArg (fun t => d j * t) (hr.pull g (b j)))

end
end Leech24.Symmetry
