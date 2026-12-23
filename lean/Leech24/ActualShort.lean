import Leech24.ShortModel

/-!
# Producing the signed model from an intermediate lattice
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {D L : Submodule ℤ Space} {G : Type*} [AddCommGroup G] [Binary G]
variable (p : Projection (twice L) D G)

def short (x : D) := x ≠ 0 ∧ q x.val < 16/3

omit [Binary G] in
theorem bound (hm : MinSq (L : Set Space) 4) {x : D} (h : p.π x = 0) (hn : x ≠ 0) :
    16 ≤ q x.val := by
  have hc : SameClass L x.val 0 := by
    simpa only [SameClass,sub_zero] using mem_twice.mp ((p.kernel _).mp h)
  exact zero_class_bound hm hc (fun he => hn (Subtype.ext he))

theorem square (hm : MinSq (L : Set Space) 4) {x y : D}
    (h : p.π x = p.π y) (hn : ¬ short x) (hy : short y) :
    16 ≤ q x.val + q y.val := by
  have h₁ : x-y ≠ 0 := fun he => hn ((sub_eq_zero.mp he).symm ▸ hy)
  have h₂ : x+y ≠ 0 := by
    intro he
    apply hn
    rw [eq_neg_of_add_eq_zero_left he]
    exact ⟨neg_ne_zero.mpr hy.1,by simpa only [Submodule.coe_neg,q_neg] using hy.2⟩
  have ha := bound p hm (show p.π (x-y) = 0 by rw [map_sub,h,sub_self]) h₁
  have hb := bound p hm (show p.π (x+y) = 0 by rw [map_add,h,xx]) h₂
  rw [Submodule.coe_sub,q_sub] at ha
  rw [Submodule.coe_add,q_add] at hb
  linarith only [ha,hb]

def actual (hd : D ≤ L) (hm : MinSq (L : Set Space) 4) : Model D G where
  p := p.π
  ok := short
  nz := by
    intro x hx he
    linarith only [bound p hm he hx.1,hx.2]
  neg := by
    intro x hx
    exact ⟨neg_ne_zero.mpr hx.1,by simpa only [Submodule.coe_neg,q_neg] using hx.2⟩
  uniq := by
    intro x y hx hy h
    have hu := short_unique hm (hd y.property) (mem_twice.mp (p.same.mp h))
      (by linarith only [hx.2]) (by linarith only [hy.2])
    exact hu.imp Subtype.ext Subtype.ext
  triple := by
    intro x y z hx hy hz he
    by_contra! ht
    have h₁ := square p hm (show p.π (x-y) = p.π z by rw [map_sub,sub,he]) ht.1 hz
    have h₂ := square p hm (show p.π (x+y) = p.π z by rw [map_add,he]) ht.2 hz
    rw [Submodule.coe_sub,q_sub] at h₁
    rw [Submodule.coe_add,q_add] at h₂
    linarith only [h₁,h₂,hx.2,hy.2,hz.2]
  halve := by
    intro x y he
    apply Subtype.ext
    have hh : x.val+x.val = y.val+y.val := congrArg Subtype.val he
    rw [← two_smul ℝ,← two_smul ℝ] at hh
    exact (smul_right_injective Space (by norm_num : (2:ℝ) ≠ 0)) hh

end
end Leech24.Short
