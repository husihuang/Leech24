import Leech24.EightOutside

/-!
# Double counting the translates of a plane
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G : Type*} [AddCommGroup G] [Binary G] {U V : AddSubgroup G}
variable {x y z u v t a b : G}
variable [Fintype G]

def size (P : G → Prop) : ℕ := (Finset.univ.filter P).card

omit [Binary G] [AddCommGroup G] in
theorem size_eq (P : G → Prop) : size P = ∑ t, if P t then 1 else 0 := by
  rw [size,Finset.card_filter]

omit [Binary G] in
theorem sum_shift (f : G → ℕ) (x : G) : ∑ t, f (t+x) = ∑ t, f t :=
  Equiv.sum_comp (Equiv.addRight x) f

variable {A : Type*} [AddCommGroup A]
namespace Model
variable (m : Model A G)

theorem sum_mass (h : Four U) : ∑ t, m.mass U t = 4*size m.S := by
  simp only [mass,hits,block,Finset.filter_filter,Finset.card_filter]
  rw [Finset.sum_comm,size_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : m.S a
  · simp only [ha,and_true,if_true,mul_one]
    have he := (block_card U a).trans h
    rw [block,Finset.card_filter] at he
    simpa only [add_comm] using he
  simp [ha]

theorem sum_two (h : Four U) (k : Four V) :
    ∑ t, ∑ x ∈ points V, m.mass U (t+x) = 16*size m.S := by
  rw [Finset.sum_comm]
  simp only [sum_shift (m.mass U),m.sum_mass h,Finset.sum_const,smul_eq_mul]
  rw [k]
  ring

end Model

theorem inside_le (h : Four U) (k : Four V) : size (inside U V) ≤ 16 := by
  let f : G × G → G := fun p => p.1+p.2
  have hi : Finset.univ.filter (inside U V) ⊆ ((points U) ×ˢ (points V)).image f := by
    intro t ht
    obtain ⟨y,hy,hu⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_image.mpr ⟨(t+y,y),Finset.mem_product.mpr
      ⟨mem_points.mpr hu,mem_points.mpr hy⟩,Short.right _ _⟩
  apply (Finset.card_le_card hi).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_product,h,k]

end
end Leech24.Short
