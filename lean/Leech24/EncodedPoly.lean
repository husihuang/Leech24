import Leech24.PolyMajorant

/-!
# Integer evaluations with verified coefficient and degree bounds
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
variable {P Q A B : ℤ[X]} {x y r : ℤ} {n m k : ℕ}

structure Code where
  value : ℤ
  bound : ℤ
  degree : ℕ

namespace Code

def lit (z : ℤ) : Code := ⟨z,|z|,0⟩
def var (r : ℤ) : Code := ⟨r,1,1⟩
def add (a b : Code) : Code := ⟨a.value+b.value,a.bound+b.bound,max a.degree b.degree⟩
def sub (a b : Code) : Code := ⟨a.value-b.value,a.bound+b.bound,max a.degree b.degree⟩
def mul (a b : Code) : Code := ⟨a.value*b.value,a.bound*b.bound,a.degree+b.degree⟩
def pow (a : Code) (n : ℕ) : Code := ⟨a.value^n,a.bound^n,a.degree*n⟩

structure Sound (r : ℤ) (a : Code) (P : ℤ[X]) : Prop where
  at_radix : P.eval r = a.value
  bound : ∃ A : ℤ[X], Covers A P ∧ A.eval 1 = a.bound
  degree : P.natDegree ≤ a.degree

namespace Sound
variable {a b : Code}

theorem lit (r z : ℤ) : Sound r (Code.lit z) (C z) :=
  ⟨eval_C,⟨_,Covers.atom z,eval_C⟩,by simp [Code.lit]⟩

theorem var (r : ℤ) : Sound r (Code.var r) X :=
  ⟨eval_X,⟨_,Covers.variable,eval_X⟩,by simp [Code.var]⟩

theorem add (h : Sound r a P) (g : Sound r b Q) :
    Sound r (a.add b) (P+Q) := by
  obtain ⟨A,ha,ea⟩ := h.bound
  obtain ⟨B,hb,eb⟩ := g.bound
  exact ⟨by rw [eval_add,h.at_radix,g.at_radix]; rfl,
    ⟨A+B,ha.plus hb,by rw [eval_add,ea,eb]; rfl⟩,
    natDegree_add_le _ _ |>.trans (max_le_max h.degree g.degree)⟩

theorem sub (h : Sound r a P) (g : Sound r b Q) :
    Sound r (a.sub b) (P-Q) := by
  obtain ⟨A,ha,ea⟩ := h.bound
  obtain ⟨B,hb,eb⟩ := g.bound
  exact ⟨by rw [eval_sub,h.at_radix,g.at_radix]; rfl,
    ⟨A+B,ha.minus hb,by rw [eval_add,ea,eb]; rfl⟩,
    natDegree_sub_le _ _ |>.trans (max_le_max h.degree g.degree)⟩

theorem mul (h : Sound r a P) (g : Sound r b Q) :
    Sound r (a.mul b) (P*Q) := by
  obtain ⟨A,ha,ea⟩ := h.bound
  obtain ⟨B,hb,eb⟩ := g.bound
  exact ⟨by rw [eval_mul,h.at_radix,g.at_radix]; rfl,
    ⟨A*B,ha.times hb,by rw [eval_mul,ea,eb]; rfl⟩,
    natDegree_mul_le.trans (Nat.add_le_add h.degree g.degree)⟩

theorem pow (h : Sound r a P) (n : ℕ) : Sound r (a.pow n) (P^n) := by
  obtain ⟨A,ha,ea⟩ := h.bound
  exact ⟨by rw [eval_pow,h.at_radix]; rfl,
    ⟨A^n,ha.power n,by rw [eval_pow,ea]; rfl⟩,
    by rw [natDegree_pow,Nat.mul_comm n]; exact Nat.mul_le_mul_right n h.degree⟩

theorem coeff_bound (h : Sound r a P) (k : ℕ) : |P.coeff k| ≤ a.bound := by
  obtain ⟨A,ha,ea⟩ := h.bound
  exact (ha.coeff_le k).trans_eq ea

end Sound
end Code

end
end Leech24.Cert
