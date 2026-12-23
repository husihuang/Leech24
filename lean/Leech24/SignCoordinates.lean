import Leech24.QuarterMetric

/-!
# Coordinated sign changes as actual linear isometries of Euclidean space
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def flip (d : Word) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => if d i = 0 then x i else -x i)

def flipZ (d : Word) (z : ZVec) : ZVec := fun i => if d i = 0 then z i else -z i

theorem flip_at (d : Word) (x : Space) (i : Ax) :
    flip d x i = if d i = 0 then x i else -x i := rfl

@[simp] theorem flip_flip (d : Word) (x : Space) : flip d (flip d x) = x := by
  ext i
  by_cases h : d i = 0 <;> simp [flip_at,h]

theorem flip_q (d : Word) (x : Space) : q (flip d x) = q x := by
  rw [q_coord,q_coord]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flip_at]
  split <;> ring

def signIso (d : Word) : Space ≃ₗᵢ[ℝ] Space where
  toFun := flip d
  invFun := flip d
  left_inv := flip_flip d
  right_inv := flip_flip d
  map_add' x y := by
    ext i; by_cases h : d i = 0 <;> simp [flip_at,h,add_comm]
  map_smul' r x := by
    ext i; by_cases h : d i = 0 <;> simp [flip_at,h]
  norm_map' x := by
    change ‖flip d x‖ = ‖x‖
    have he := flip_q d x
    unfold q at he
    nlinarith [norm_nonneg x,norm_nonneg (flip d x)]

@[simp] theorem sign_twice (d : Word) (x : Space) : signIso d (signIso d x) = x := flip_flip d x

theorem flipZ_even (d : Word) (z : ZVec) : 2 ∣ tot (flipZ d z) - tot z := by
  rw [tot_eq,tot_eq,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  unfold flipZ
  split <;> omega

theorem sign_iv (d : Word) (z : ZVec) : signIso d (iv z) = iv (flipZ d z) := by
  ext i
  change flip d (iv z) i = _
  rw [flip_at,iv_at,iv_at,flipZ]
  split <;> simp

theorem sign_half (d c : Word) : signIso d (half c) = half c - iv (carry d c) := by
  ext i
  change flip d (half c) i = _
  rw [flip_at,PiLp.sub_apply,iv_at,carry]
  by_cases he : d i = 0
  · simp [he,bit_eq_zero.mpr he]
  · simp [he,bit_eq_one.mpr he,half]
    ring

theorem sign_quarter (d : Word) : signIso d (quarter 0) = quarter d := by
  ext i
  change flip d (quarter 0) i = _
  rw [flip_at,quarter_at,quarter_at]
  by_cases he : d i = 0
  · simp [he,bit_eq_zero.mpr he]
  · simp [he,bit_eq_one.mpr he]; norm_num

end
end Leech24.Frame
