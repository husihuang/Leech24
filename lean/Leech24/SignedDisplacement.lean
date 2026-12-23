import Leech24.SignedExample

/-!
# An explicit displacement giving a specified covector on the deformed lattice
-/
namespace Leech24.SignedWeights
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

open Intrusion Frame.Shell
variable {S : Strain P} {j : Fin r → Fin n} {a : Fin r} {i : Fin n}

def scale (n : ℕ) : ℝ := 7*n/640

def preimage (n : ℕ) (x : Space) :=
  scale n • ((220/223:ℝ) • x + ((220/217-220/223)*x 2) • basisVec 2)

def distFormula (n : ℕ) (l v : ℝ) :=
  223/220*l - 6/220*v - 2*scale n*l +
    scale n ^ 2 * (220/223*l + (220/217-220/223)*v)

namespace ExampleMap

variable (h : ExampleMap P)
include h

theorem displacement (n : ℕ) (x y : Space) :
    ⟪P y,P (preimage n x)⟫ = scale n * ⟪y,x⟫ := by
  rw [h.pair,preimage,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,coord_right]
  simp only [PiLp.smul_apply,smul_eq_mul,PiLp.add_apply,basis_at,ite_true]
  ring

theorem distance (n : ℕ) (x : Space) :
    distanceSq P (P (preimage n x)) x = distFormula n (q x) ((x 2)^2) := by
  have he : q (P (preimage n x)) = scale n * ⟪preimage n x,x⟫ := by
    rw [q,← real_inner_self_eq_norm_sq,h.displacement]
  rw [distanceSq,q_sub,he,h.displacement,h.eval,real_inner_self_eq_norm_sq,← q]
  rw [preimage,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,coord_left,real_inner_self_eq_norm_sq,← q,distFormula]
  ring

end ExampleMap

omit [NeZero r] in
theorem coordinate_square (C v : ZVec) :
    (relative n C v 2)^2 = (Cycles.offset n C v 2:ℝ)^2/(8*n^2) := by
  rw [relative_eq,siteNum]
  simp only [PiLp.smul_apply,smul_eq_mul,iv_at,mul_pow,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),div_eq_mul_inv,mul_inv]
  ring

end
end Leech24.SignedWeights
