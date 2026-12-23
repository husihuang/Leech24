import Leech24.ShellSections

/-!
# The three shell counts (D3) by counting sums of two minimal vectors
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

variable {h : Golay C} {r t : ℝ}

theorem incidence (hx : x ∈ sphere h 4) (hr : r = 8 + 2*t) :
    (sectionAt h x t).card = ({v ∈ sphere h r | ⟪x,v⟫ = 4+t}).card := by
  obtain ⟨hx,h4⟩ := mem_sphere.mp hx
  refine Finset.card_bij' (fun y _ => x+y) (fun v _ => v-x) ?_ ?_
    (fun _ _ => add_sub_cancel_left _ _) (fun _ _ => add_sub_cancel _ _)
  · intro y hy
    obtain ⟨hy,ht⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy,hy'⟩ := mem_sphere.mp hy
    rw [real_inner_comm] at ht
    exact Finset.mem_filter.mpr ⟨mem_sphere.mpr ⟨h.lattice.add_mem hx hy,
      by rw [q_add]; linarith⟩,
      by rw [inner_add_right,real_inner_self_eq_norm_sq,← q,h4,ht]⟩
  intro v hv
  obtain ⟨hv,ht⟩ := Finset.mem_filter.mp hv
  obtain ⟨hv,hv'⟩ := mem_sphere.mp hv
  rw [real_inner_comm] at ht
  exact Finset.mem_filter.mpr ⟨mem_sphere.mpr ⟨h.lattice.sub_mem hv hx,
    by rw [q_sub]; linarith⟩,by rw [inner_sub_left,real_inner_self_eq_norm_sq,← q]; linarith⟩

theorem sum_counts (h : Golay C) (r t : ℝ) (hr : r = 8 + 2*t)
    (a b : ℕ) (ha : ∀ x ∈ sphere h 4, (sectionAt h x t).card = a)
    (hb : ∀ y ∈ sphere h r, (sectionAt h y (4+t)).card = b) :
    196560 * a = (sphere h r).card * b := by
  have hg (x) (hx : x ∈ sphere h 4) :
      (∑ v ∈ sphere h r, if ⟪x,v⟫ = 4+t then 1 else 0) = a := by
    rw [Finset.sum_boole,Nat.cast_id,← incidence hx hr,ha x hx]
  have hf (v) (hv : v ∈ sphere h r) :
      (∑ x ∈ sphere h 4, if ⟪x,v⟫ = 4+t then 1 else 0) = b := by
    rw [Finset.sum_boole,Nat.cast_id,← hb _ hv]; rfl
  have hh := Finset.sum_comm (s := sphere h 4) (t := sphere h r)
    (f := fun x v => if ⟪x,v⟫ = 4+t then (1:ℕ) else 0)
  rw [Finset.sum_congr rfl hg,Finset.sum_congr rfl hf,Finset.sum_const,
    Finset.sum_const,smul_eq_mul,smul_eq_mul,first_card] at hh
  exact hh

theorem six_card (h : Golay C) : (sphere h 6).card = 16773120 := by
  have hh := sum_counts h 6 (-1) (by norm_num) 47104 552
    (fun _ hx => card_minusOne hx) (fun _ hy => by norm_num; exact card_three hy)
  omega

theorem eight_card (h : Golay C) : (sphere h 8).card = 398034000 := by
  have hh := sum_counts h 8 0 (by norm_num) 93150 46
    (fun _ hx => card_zero hx) (fun _ hy => by rw [add_zero]; exact card_four hy)
  omega

theorem equation_D3 (h : Golay C) : (sphere h 4).card = 196560 ∧
    (sphere h 6).card = 16773120 ∧ (sphere h 8).card = 398034000 :=
  ⟨first_card h,six_card h,eight_card h⟩

end Shell

end
end Leech24.Frame
