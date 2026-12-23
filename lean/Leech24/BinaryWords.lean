import Leech24.GridMetric

/-!
# Binary carries, support and parity reduction of integral coordinates
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def bits (c : Word) : ZVec := fun i => ((c i).val:ℤ)
def wt (c : Word) := tot (bits c)
def supp (c : Word) := Finset.univ.filter (fun i => c i ≠ 0)
def meet (c d : Word) := dot (bits c) (bits d)
def carry (c d : Word) : ZVec := fun i => bits c i * bits d i

def red : ZVec →+ Word where
  toFun z i := (z i : ZMod 2)
  map_zero' := by ext i; simp
  map_add' v w := by ext i; simp

@[simp] theorem red_at (z : ZVec) (i : Ax) : red z i = (z i : ZMod 2) := rfl

@[simp] theorem red_bits (c : Word) : red (bits c) = c := by
  ext i
  simp [bits]

@[simp] theorem bits_zero : bits 0 = 0 := by ext; simp [bits]

theorem bits_injective : Function.Injective bits :=
  Function.LeftInverse.injective red_bits

theorem bits_cases (c : Word) (i : Ax) : bits c i = 0 ∨ bits c i = 1 := by
  have := (c i).val_lt
  unfold bits
  omega

theorem bit_eq_zero {c : Word} {i : Ax} : bits c i = 0 ↔ c i = 0 := by
  exact (by decide : ∀ a : ZMod 2, (a.val:ℤ) = 0 ↔ a = 0) (c i)

theorem bit_eq_one {c : Word} {i : Ax} : bits c i = 1 ↔ c i ≠ 0 := by
  rw [← bit_eq_zero.ne]
  have := bits_cases c i
  omega

@[simp] theorem mem_supp {c : Word} {i : Ax} : i ∈ supp c ↔ bits c i = 1 := by
  simp [supp,bit_eq_one]

theorem wt_card (c : Word) : wt c = ((supp c).card:ℤ) := by
  have he i : bits c i = if c i ≠ 0 then (1:ℤ) else 0 := by
    by_cases h : c i = 0
    · simp [h,bit_eq_zero.mpr h]
    · rw [if_pos h,bit_eq_one.mpr h]
  rw [wt,tot_eq]
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,supp]

theorem bits_self (c : Word) : meet c c = wt c := by
  unfold meet dot wt
  rw [tot_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases bits_cases c i with h|h <;> simp [h]

theorem bits_add (c d : Word) : bits (c+d) + (carry c d + carry c d) = bits c + bits d := by
  have he : ∀ x y : ZMod 2, ((x+y).val:ℤ) +
      ((x.val:ℤ)*y.val + (x.val:ℤ)*y.val) = x.val+y.val := by decide
  ext i
  exact he (c i) (d i)

theorem wt_add (c d : Word) : wt (c+d) + 2*meet c d = wt c + wt d := by
  have he := congrArg tot (bits_add c d)
  simp only [map_add] at he
  change wt (c+d) + (meet c d + meet c d) = wt c + wt d at he
  linarith

theorem red_zero {z : ZVec} : red z = 0 ↔ ∃ w : ZVec, z = w + w := by
  constructor
  · intro h
    have hh i : (2:ℤ) ∣ z i := by
      have he := congrFun h i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he
    choose w hw using hh
    exact ⟨w,funext fun i => by rw [hw,Pi.add_apply,two_mul]⟩
  · rintro ⟨w,rfl⟩
    ext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
      (by simp only [Pi.add_apply,Nat.cast_ofNat]; omega)

theorem red_eq {v w : ZVec} : red v = red w ↔ ∃ z, v-w = z+z := by
  rw [← sub_eq_zero,← map_sub,red_zero]

theorem split_red (z : ZVec) : ∃ w : ZVec, z = bits (red z) + (w+w) := by
  obtain ⟨w,hw⟩ := red_eq.mp (red_bits (red z)).symm
  exact ⟨w,by rw [← hw]; abel⟩

end
end Leech24.Frame
