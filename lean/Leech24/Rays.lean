import Leech24.CycleDual

/-!
# A homogeneous cone, with the constant ray treated separately
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

structure Ray (n : ℕ) where
  a : ℝ
  p : Fin n → ℝ

namespace Ray
variable {V W : Ray n}

def u (V : Ray n) (i : Fin n) := V.a + lap V.p i
def Feasible (V : Ray n) := (∀ i, 0 ≤ V.p i) ∧ (∀ i, 0 ≤ V.u i)

def price (V : Ray n) (d : Fin n → ℝ) (B : ℝ) :=
  V.a*((n:ℝ)*B) + ∑ i, V.p i * d i

def sub (V W : Ray n) (t : ℝ) : Ray n :=
  ⟨V.a - t*W.a,fun i => V.p i - t*W.p i⟩

theorem sub_u (V W : Ray n) (t : ℝ) (i : Fin n) :
    (V.sub W t).u i = V.u i - t*W.u i := by
  simp only [sub,u,lap]; ring

omit [NeZero n] in
theorem sub_price (V W : Ray n) (t : ℝ) (d : Fin n → ℝ) (B : ℝ) :
    (V.sub W t).price d B = V.price d B - t*W.price d B := by
  simp only [price,sub,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]; ring

theorem u_sum (V : Ray n) : ∑ i, V.u i = (n:ℝ)*V.a := by
  rw [show V.u = fun i => V.a + lap V.p i from rfl,sum_add_distrib,lap_sum,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Feasible.level (h : V.Feasible) : 0 ≤ V.a := by
  have hi : 0 ≤ (n:ℝ)*V.a := V.u_sum ▸ sum_nonneg (fun i _ => h.2 i)
  exact nonneg_of_mul_nonneg_right hi (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

theorem Feasible.constant (h : V.Feasible) (he : V.a = 0) (i : Fin n) :
    V.p i = V.p 0 := by
  apply lap_const
  intro j
  have hz : ∑ j, V.u j = 0 := by rw [V.u_sum,he,mul_zero]
  have hj := (sum_eq_zero_iff_of_nonneg (fun i _ => h.2 i)).mp hz j (mem_univ _)
  rwa [u,he,zero_add] at hj

theorem Feasible.flat (h : V.Feasible) (he : V.a = 0) (hd : 0 < ∑ i, d i)
    (B : ℝ) : 0 ≤ V.price d B := by
  unfold price
  rw [he,zero_mul,zero_add]
  simp_rw [h.constant he]
  rw [← mul_sum]
  exact mul_nonneg (h.1 _) hd.le

theorem Feasible.obstruction (h : V.Feasible) (hd : 0 < ∑ i, d i)
    (hh : 0 < V.a + ∑ i, V.p i) (hp : V.price d B ≤ 0) : 0 < V.a := by
  rcases h.level.eq_or_lt with he|he
  · rw [← he,zero_add] at hh
    have ha (i : Fin n) := h.constant he.symm i
    simp_rw [ha] at hh
    have hc : 0 < V.p 0 := by
      by_contra! hn
      exact (sum_nonpos (fun _ _ => hn)).not_gt hh
    apply False.elim
    apply hp.not_gt
    rw [price,← he,zero_mul,zero_add]
    simp_rw [ha]
    rw [← mul_sum]
    exact mul_pos hc hd
  exact he
end Ray

end
end Leech24.Cycles
