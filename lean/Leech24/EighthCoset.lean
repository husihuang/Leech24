import Leech24.TorusLifts
import Leech24.WeightSeven

/-!
# The actual affine code attached to an order-eight element
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def eighth (c : Word) := (1/2:ℝ) • quarter 0 - half c
def affinePoint (c : Word) (t : ℝ) := (1/8:ℝ) • iv (bits 1) - t • iv (bits c)

theorem eighth_formula (c : Word) : eighth c = affinePoint c (1/2) := by
  ext i
  simp [eighth,affinePoint,quarter_at,half]
  ring

theorem eighth_double (c : Word) : eighth c + eighth c = quarter 0 - iv (bits c) := by
  rw [eighth,← two_smul ℝ,smul_sub,smul_smul,two_smul,half_double]
  norm_num

theorem eighth_add (a c : Word) :
    eighth (a+c) = eighth a - half c + iv (carry a c) := by
  rw [eighth,eighth,show half (a+c) = half a + half c - iv (carry a c) by
    rw [half_add,add_sub_cancel_right]]
  abel

variable {N : Submodule ℤ Space} {g : Space} {d a : Word}

theorem eighth_split {x : Space} {z : ZVec} (he : x+x = quarter 0 + iv z) :
    ∃ a w, x = eighth a + iv w := by
  have hh : ((1/2:ℝ) • quarter 0-x)+((1/2:ℝ) • quarter 0-x) = iv (-z) := by
    rw [show ∀ a b : Space, (a-b)+(a-b) = a+a-(b+b) by intros; abel,he,
      ← two_smul ℝ,smul_smul,map_neg]
    norm_num
  obtain ⟨w,hw⟩ := half_from_double hh
  exact ⟨red (-z),-w,by rw [eighth,map_neg iv w,← eq_sub_iff_add_eq.mp hw.symm]; abel⟩

theorem eighth_affine (h₄ : Doubles N) (hg : g ∈ N) (he : Four (g+g)) :
    ∃ d a, ∀ c : code N, ModIn N (signIso d (eighth (a+c.val))) := by
  obtain ⟨d,z,h⟩ := h₄.nearest (N.add_mem hg hg) he
  have ha := congrArg (signIso d) h
  rw [map_add,map_add,← sign_quarter d,sign_twice,sign_iv] at ha
  obtain ⟨a,w,hw⟩ := eighth_split ha
  have hp : ModIn N (signIso d (eighth a)) := by
    refine ⟨flipZ d w,?_⟩
    rw [← sign_iv,← map_add,← hw,sign_twice]
    exact hg
  refine ⟨d,a,fun c => ?_⟩
  rw [eighth_add,map_add,map_sub,sign_iv]
  exact (hp.sub (ModIn.sign_half c.property d)).shift _

theorem eighth_odd (hN : ExactGrid N) (h : NoNearest N)
    (hx : ModIn N (signIso d (eighth a))) : Odd (wt a) := by
  have hd := hx.double hN
  rw [← map_add,eighth_double,map_sub,sign_quarter,sign_iv,sub_eq_add_neg,← map_neg] at hd
  have he := Int.odd_iff.mp (h.odd hN hd)
  rw [map_neg] at he
  rw [Int.odd_iff,wt]
  have ht := flipZ_even d (bits a)
  omega

theorem fourth_one (h₄ : Doubles N) (hg : g ∈ N) (he : Four (g+g)) :
    (1:Word) ∈ code N := doubled_one h₄ (N.add_mem hg hg) he

end
end Leech24.Frame
