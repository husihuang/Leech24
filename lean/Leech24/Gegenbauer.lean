import Leech24.Harmonic

/-!
# Positive semidefiniteness of all the zonal kernels used in the certificates
-/
namespace Leech24.Zonal
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame MvPolynomial

def leading : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*n+22:ℝ)*leading n

theorem leading_pos (n : ℕ) : 0 < leading n := by
  induction n with
  | zero => rw [leading]; norm_num
  | succ n ih => rw [leading]; positivity

theorem solid_lead (x : Space) (hx : q x = 1) (n : ℕ) :
    ∃ r : Poly, solid x n = C (leading n) * lin x ^ n + rad*r := by
  induction n with
  | zero => exact ⟨0,by simp [solid,leading]⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨(2*(n:Poly)+22)*lin x*r-direction x (solid x n),?_⟩
    rw [(solid_step x hx n).1,leading,map_mul,map_add,map_mul,map_natCast,
      map_ofNat,map_ofNat,pow_succ,hr]
    ring

def raw {R : Type*} [CommRing R] (t : R) : ℕ → R
  | 0 => 1
  | 1 => 22*t
  | n+2 => (2*(n:R)+24)*t*raw t (n+1) - ((n:R)+1)*(n+22)*raw t n

theorem raw_step (n : ℕ) : raw (1:ℝ) (n+1) = (n+22:ℝ)*raw 1 n := by
  induction n with
  | zero => norm_num [raw]
  | succ n ih =>
    rw [raw,ih,Nat.cast_succ]
    ring

theorem raw_pos (n : ℕ) : 0 < raw (1:ℝ) n := by
  induction n with
  | zero => rw [raw]; norm_num
  | succ n ih => rw [raw_step]; positivity

theorem solid_eval (x y : Space) (hy : q y = 1) (n : ℕ) :
    eval y (solid x n) = raw ⟪x,y⟫ n := by
  induction n using Nat.twoStepInduction
  · rw [solid,raw,map_one]
  · rw [solid,raw,map_mul,lin_eval,map_natCast]; norm_num
  · rename_i n ha hb
    rw [solid,raw,map_sub,map_mul,map_mul,map_mul,map_mul,map_natCast,map_natCast,
      rad_eval,hy,lin_eval,ha,hb]
    push_cast; ring

theorem pair_solid (x y : Space) (hx : q x = 1) (hy : q y = 1) (n : ℕ) :
    fischer n (solid x n) (solid y n) =
      leading n * (n.factorial:ℝ)^2 * raw ⟪x,y⟫ n := by
  obtain ⟨r,hr⟩ := solid_lead y hy n
  rw [hr,fischer_add,radial_zero _ _ _ (solid_harmonic x hx n),add_zero,fischer_C,
    symmetry,(solid_hom x n).reproduce,solid_eval x y hy,mul_assoc]

def kernel {R : Type*} [Field R] (n : ℕ) (t : R) := raw t n / raw 1 n

theorem kernel_one (n : ℕ) : kernel n (1:ℝ) = 1 := div_self (raw_pos _).ne'

theorem kernel_positive {ι : Type*} (s : Finset ι) (x : ι → Space)
    (hx : ∀ i ∈ s, q (x i) = 1) (n : ℕ) (a : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i*a j*kernel n ⟪x i,x j⟫ := by
  let v (i : ι) := C (a i) * solid (x i) n
  have he (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      fischer n (v i) (v j) = leading n * (n.factorial:ℝ)^2 * raw 1 n *
        (a i*a j*kernel n ⟪x i,x j⟫) := by
    unfold v
    rw [fischer_C,symmetry,fischer_C,symmetry,pair_solid _ _ (hx _ hi) (hx _ hj),kernel]
    have ht := (raw_pos n).ne'
    field_simp
  have hh := fischer_pos n (∑ i ∈ s, v i)
  have hs : fischer n (∑ i ∈ s, v i) (∑ i ∈ s, v i) =
      leading n * (n.factorial:ℝ)^2 * raw 1 n *
        ∑ i ∈ s, ∑ j ∈ s, a i*a j*kernel n ⟪x i,x j⟫ := by
    rw [fischer_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [symmetry,fischer_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => he i hi j hj)
  rw [hs] at hh
  have hp := leading_pos n
  have ht := raw_pos n
  have hn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem kernel_sum {ι : Type*} (s : Finset ι) (x : ι → Space)
    (hx : ∀ i ∈ s, q (x i) = 1) (n : ℕ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, kernel n ⟪x i,x j⟫ := by
  simpa using kernel_positive s x hx n (fun _ => 1)

end
end Leech24.Zonal
