import Leech24.ElevenDesign

/-!
# Parallel sections of the minimal shell from the 11-design equations
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

def sectionAt (h : Golay C) (y : Space) (t : ℝ) :=
  (sphere h 4).filter fun x => ⟪x,y⟫ = t

def both (t a : ℝ) := (if a = t then (1:ℝ) else 0) + if -a = t then 1 else 0

theorem sum_both (h : Golay C) (y : Space) (t : ℝ) :
    (∑ x ∈ sphere h 4, both t ⟪x,y⟫) = 2*(sectionAt h y t).card := by
  have he := sum_neg h (fun x => if ⟪x,y⟫ = t then (1:ℝ) else 0)
  simp only [inner_neg_left] at he
  rw [show (∑ x ∈ sphere h 4, both t ⟪x,y⟫) = _ from Finset.sum_add_distrib,he,
    Finset.sum_boole,← two_mul]
  rfl

variable {h : Golay C} {r : ℝ}

theorem integral_range (hx : x ∈ sphere h 4) (hy : y ∈ sphere h r) :
    ∃ k : ℤ, ⟪x,y⟫ = k ∧ ((r = 4 ∧ (k = 4 ∨ k = -4)) ∨
      (-r/2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ r/2)) := by
  obtain ⟨hy,hq⟩ := mem_sphere.mp hy
  have hm := (mem_sphere.mp hx).2
  by_cases he : y = x
  · subst y
    rw [real_inner_self_eq_norm_sq,← q,hm]
    exact ⟨4,by norm_num,Or.inl ⟨hq.symm.trans hm,Or.inl rfl⟩⟩
  by_cases ho : y = -x
  · subst y
    rw [q_neg] at hq
    rw [inner_neg_right,real_inner_self_eq_norm_sq,← q,hm]
    exact ⟨-4,by norm_num,Or.inl ⟨hq.symm.trans hm,Or.inr rfl⟩⟩
  obtain ⟨k,hk⟩ := (even_lattice h).self_dual_subset (mem_sphere.mp hx).1 _ hy
  exact ⟨_,hk,Or.inr (by rw [← hq,← hk]; exact dot_bounds hx hy he ho)⟩

theorem count_section (hy : y ∈ sphere h r) (t w p a b c d : ℝ)
    (he : ∀ k : ℤ, ((r = 4 ∧ (k = 4 ∨ k = -4)) ∨
      (-r/2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ r/2)) →
      w*both t k = p + a*k^2 + b*k^4 + c*k^6 + d*k^8) :
    w*(2*(sectionAt h y t).card) = 196560*p + a*(32760*r) + b*(15120*r^2) +
      c*(10800*r^3) + d*(10080*r^4) := by
  have hp (x) (hx : x ∈ sphere h 4) : w*both t ⟪x,y⟫ =
      p + a*⟪x,y⟫^2 + b*⟪x,y⟫^4 + c*⟪x,y⟫^6 + d*⟪x,y⟫^8 := by
    obtain ⟨k,hk,hr⟩ := integral_range hx hy
    rw [hk,he k hr]
  obtain ⟨h2,h4,h6,h8,_⟩ := even_moments h y
  unfold powSum at h2 h4 h6 h8
  rw [← sum_both,Finset.mul_sum,Finset.sum_congr rfl hp]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,first_card,
    Nat.cast_ofNat,← Finset.mul_sum,h2,h4,h6,h8,(mem_sphere.mp hy).2,pow_one]

theorem card_minusOne (hy : y ∈ sphere h 4) : (sectionAt h y (-1)).card = 47104 := by
  have hh := count_section hy (-1) 45 0 64 (-20) 1 0 (by
    intro k hk
    rcases hk with ⟨hr,rfl|rfl⟩|⟨hl,hu⟩
    · norm_num [both] at *
    · norm_num [both] at *
    have hl' : -2 ≤ k := by exact_mod_cast (show (-2:ℝ) ≤ (k:ℝ) by linarith)
    have hu' : k ≤ 2 := by exact_mod_cast (show (k:ℝ) ≤ 2 by linarith)
    interval_cases k <;> norm_num [both])
  exact_mod_cast (show ((sectionAt h y (-1)).card:ℝ) = 47104 by linarith)

theorem card_zero (hy : y ∈ sphere h 4) : (sectionAt h y 0).card = 93150 := by
  have hh := count_section hy 0 32 64 (-84) 21 (-1) 0 (by
    intro k hk
    rcases hk with ⟨hr,rfl|rfl⟩|⟨hl,hu⟩
    · norm_num [both] at *
    · norm_num [both] at *
    have hl' : -2 ≤ k := by exact_mod_cast (show (-2:ℝ) ≤ (k:ℝ) by linarith)
    have hu' : k ≤ 2 := by exact_mod_cast (show (k:ℝ) ≤ 2 by linarith)
    interval_cases k <;> norm_num [both])
  exact_mod_cast (show ((sectionAt h y 0).card:ℝ) = 93150 by linarith)

theorem card_three (hy : y ∈ sphere h 6) : (sectionAt h y 3).card = 552 := by
  have hh := count_section hy 3 360 0 4 (-5) 1 0 (by
    intro k hk
    rcases hk with ⟨hr,rfl|rfl⟩|⟨hl,hu⟩
    · norm_num [both] at *
    · norm_num [both] at *
    have hl' : -3 ≤ k := by exact_mod_cast (show (-3:ℝ) ≤ (k:ℝ) by linarith)
    have hu' : k ≤ 3 := by exact_mod_cast (show (k:ℝ) ≤ 3 by linarith)
    interval_cases k <;> norm_num [both])
  exact_mod_cast (show ((sectionAt h y 3).card:ℝ) = 552 by linarith)

theorem card_four (hy : y ∈ sphere h 8) : (sectionAt h y 4).card = 46 := by
  have hh := count_section hy 4 20160 0 (-36) 49 (-14) 1 (by
    intro k hk
    rcases hk with ⟨hr,rfl|rfl⟩|⟨hl,hu⟩
    · norm_num [both] at *
    · norm_num [both] at *
    have hl' : -4 ≤ k := by exact_mod_cast (show (-4:ℝ) ≤ (k:ℝ) by linarith)
    have hu' : k ≤ 4 := by exact_mod_cast (show (k:ℝ) ≤ 4 by linarith)
    interval_cases k <;> norm_num [both])
  exact_mod_cast (show ((sectionAt h y 4).card:ℝ) = 46 by linarith)

end Shell

end
end Leech24.Frame
