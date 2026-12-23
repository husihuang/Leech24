import Leech24.CoreDefect

/-!
# The cross terms from an additional line
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
variable {v : ℝ}

def adjoin {α : Type*} (f : Ax → α) (u : α) : Option Ax → α
  | none => u
  | some i => f i

theorem defect_adjoin (f : Ax → Space) (c : Ax → ℝ) (u : Space) (d : ℝ) :
    defect (adjoin f u) (adjoin c d) =
    defect f c + 2*d*ray f c u + (d*q u)^2 - 2*d*q u := by
  simp only [defect,Fintype.sum_option,adjoin,Finset.sum_add_distrib]
  have he : ∑ i, d*c i*⟪u,f i⟫^2 = d * ray f c u := by
    rw [ray,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi : ∑ i, c i*d*⟪f i,u⟫^2 = d * ray f c u := by
    rw [ray,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (f i) u]; ring
  rw [he,hi,real_inner_self_eq_norm_sq,← q]
  ring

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
    (hp : q p ≤ s) (hn : p ≠ 0) (he : ∀ i, 2*⟪p,f i⟫ = t i+s)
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
  rw [proj,show (Z₀ t+2*s*Y₀ t+s^2*X₀ t)/(4*s) = ray f (c t) p/s by rw [hh]; ring]
  have hs := a.pos
  gcongr

theorem Columns.no_extra (a : Columns f t s)
    (hp : q p ≤ s) (he : ∀ i, 2*⟪p,f i⟫ = t i+s) (m : Ax)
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
end Leech24.Extraction
