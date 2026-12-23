import Leech24.ShellMoments

/-!
# The spherical 11-design in directional moment form
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

theorem sum_neg (h : Golay C) (f : Space → ℝ) :
    (∑ x ∈ sphere h 4, f (-x)) = ∑ x ∈ sphere h 4, f x := by
  refine Finset.sum_bij' (fun a _ => -a) (fun b _ => -b)
    (fun _ ha => neg_mem ha) (fun _ hb => neg_mem hb)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)

theorem odd_moments (h : Golay C) (u : Space) (k : ℕ) (hk : Odd k) : powSum h u k = 0 := by
  have hh := sum_neg h (fun x => ⟪x,u⟫^k)
  simp only [inner_neg_left,hk.neg_pow,Finset.sum_neg_distrib] at hh
  unfold powSum; linarith

/-- Directional moment of the uniform measure on the unit sphere in dimension 24. -/
def uniformMoment (u : Space) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k+2 => ((k:ℝ)+1)/((k:ℝ)+24) * q u * uniformMoment u k

theorem uniform_odd (u : Space) (n : ℕ) : uniformMoment u (2*n+1) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,uniformMoment,ih,mul_zero]

theorem uniform_all (h : Golay C) (u : Space) (k : ℕ) (hk : k ≤ 11) :
    powSum h u k = 196560 * 2^k * uniformMoment u k := by
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨j,rfl⟩ := he
    obtain ⟨m2,m4,m6,m8,m10⟩ := even_moments h u
    have hj : j ≤ 5 := by omega
    interval_cases j
    · norm_num [powSum,uniformMoment,first_card]
    all_goals norm_num [m2,m4,m6,m8,m10,uniformMoment]; ring
  rw [odd_moments h u k ho]
  obtain ⟨n,rfl⟩ := ho
  rw [uniform_odd,mul_zero]

theorem spherical_design (h : Golay C) (u : Space) (k : ℕ) (hk : k ≤ 11) :
    (∑ x ∈ sphere h 4, ⟪unitPt x,u⟫^k) = (sphere h 4).card * uniformMoment u k := by
  simp only [unitPt,real_inner_smul_left,mul_pow,← Finset.mul_sum,first_card]
  rw [← powSum,uniform_all h u k hk]
  push_cast
  rw [one_div,inv_pow]
  field_simp

end Shell

end
end Leech24.Frame
