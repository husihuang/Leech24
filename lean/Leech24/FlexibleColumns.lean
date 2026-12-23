import Leech24.FlexibleDiagonal

/-!
# An extra column contradicts the regularized rank test
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}

structure Columns (f : Ax → Space) (t : Ax → ℝ) (s : ℝ)  : Prop extends Diagonal t s where
  norm : ∀ i, q (f i) = 1+t i
  pair : ∀ i j, i ≠ j → 2*|⟪f i,f j⟫| ≤ t i+t j

theorem Columns.row (a : Columns f t s) (i : Ax) :
    (∑ j, c t i*c t j*⟪f i,f j⟫^2) ≤ (∑ j, c t i*c t j*((t i+t j)^2/4)) + c t i := by
  have hs (j : Ax) : c t i*c t j*⟪f i,f j⟫^2 ≤
      c t i*c t j*((t i+t j)^2/4) + if i = j then c t i else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq,← q,a.norm]
      linarith only [congrArg (fun x : ℝ => c t i*x) (a.split i)]
    rw [if_neg h,add_zero]
    exact mul_le_mul_of_nonneg_left (pair_square (a.pair i j h))
      (mul_pos (a.c_pos _) (a.c_pos _)).le
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)

theorem Columns.defect_upper (a : Columns f t s) :
    defect f (c t) ≤ (X₀ t*Z₀ t + Y₀ t^2)/2 := by
  have ha := Finset.sum_le_sum (s := Finset.univ) fun i _ => a.row i
  rw [Finset.sum_add_distrib,sum_pair_sq] at ha
  have hb : 2*(∑ i, c t i * q (f i)) = (∑ i, c t i) + 24 := by
    have hh (i : Ax) : 2*(c t i * q (f i)) = c t i + 1 := by
      rw [a.norm]; linarith only [a.split i]
    rw [Finset.mul_sum]
    simp only [hh,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Ax,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  unfold defect
  linarith only [ha,hb]


variable {v : ℝ}

theorem cross_bound (a : Diagonal t s)
    (hu : ∀ i, 2*|⟪u,f i⟫| ≤ v+t i) :
    ray f (c t) u ≤ (X₀ t*v^2 + 2*Y₀ t*v + Z₀ t)/4 := by
  rw [← sum_weighted_sq,Finset.sum_div,ray]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (pair_square (hu i)) (a.c_pos i).le

theorem extra_upper (a : Columns f t s) (hv : 0 ≤ v) (hvz : v ≤ z)
    (hn : q u = 1+v) (hu : ∀ i, 2*|⟪u,f i⟫| ≤ v+t i) :
    defect (adjoin f u) (adjoin (c t) (2*extra v)) ≤ energy (X₀ t) (Y₀ t) (Z₀ t) z := by
  have ht := mul_le_mul_of_nonneg_left (cross_bound a.toDiagonal hu) (extra_pos hv).le
  have he := extra_monotone a.X_nonneg a.Z_le hv hvz
  have hh : 2*extra v*q u = 74/100 := by rw [hn]; linarith only [extra_mul hv]
  rw [defect_adjoin,hh,energy]
  linarith only [ht,a.defect_upper,he,hh]

theorem extra_lower (a : Columns f t s) (hv : 0 ≤ v)
    (hp : q p ≤ room s) (hn : p ≠ 0) (he : ∀ i, 2*⟪p,f i⟫ = t i+s)
    (u : Space) {r : ℝ} (hr : 0 ≤ r) :
    2*r*proj (X₀ t) (Y₀ t) (Z₀ t) s - r^2 ≤
      defect (adjoin f u) (adjoin (c t) (2*extra v)) := by
  have hd : ∀ i, 0 ≤ adjoin (c t) (2*extra v) i := by
    rintro (_|i)
    · exact mul_nonneg zero_le_two (extra_pos hv).le
    exact (a.c_pos i).le
  have hh : ray f (c t) p = (Z₀ t+2*s*Y₀ t+s^2*X₀ t)/4 := by
    rw [show Z₀ t + 2*s*Y₀ t + s^2*X₀ t = X₀ t*s^2 + 2*Y₀ t*s + Z₀ t by ring,
      ← sum_weighted_sq,Finset.sum_div,ray]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm s,← he i]; ring
  apply le_trans _ (ray_bound (adjoin f u) _ hn hp hd hr)
  have hi : ray f (c t) p ≤ ray (adjoin f u) (adjoin (c t) (2*extra v)) p := by
    simp only [ray,Fintype.sum_option,adjoin]
    exact le_add_of_nonneg_left (mul_nonneg (hd none) (sq_nonneg _))
  rw [proj,show (Z₀ t+2*s*Y₀ t+s^2*X₀ t)/(4*room s) = ray f (c t) p/room s by rw [hh]; ring]
  have hs := room_pos a.pos
  gcongr

theorem Columns.no_extra (a : Columns f t s)
    (hp : q p ≤ room s) (he : ∀ i, 2*⟪p,f i⟫ = t i+s) (m : Ax)
    (hv : 0 ≤ v) (hvz : v ≤ t m)
    (hn : q u = 1+v) (hu : ∀ i, 2*|⟪u,f i⟫| ≤ v+t i) : False := by
  have hne : p ≠ 0 := by
    intro h
    have hx := he 1
    rw [h,inner_zero_left] at hx
    linarith only [hx,a.pos,a.lower 1 (by decide)]
  apply rank_test a.pos a.small a.X_eq a.X_nonneg a.Y_nonneg
    (hv.trans hvz) (a.upper m) (a.Z_lower m)
  exact fun _ hr => (extra_lower a hv hp hne he u hr).trans
    (extra_upper a hv hvz hn hu)

end
end Leech24.Extraction.Flexible
