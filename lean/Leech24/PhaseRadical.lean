import Leech24.PhasePresentation
import Leech24.ModelMetric

/-!
# The radical and the allowed frequency in Appendix I.3
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

theorem axes (i j : Ax) :
    ⟪basisVec i,basisVec j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq,← q,basis_norm,if_pos rfl]
  exact (basis_orth h).trans (if_neg h).symm

theorem against_a (e : H) :
    2*⟪lift e,a⟫ = 3*(e.1.val:ℝ) + e.2.1.val/2 + 2*e.2.2.val := by
  simp (config := {decide := true}) [lift,a,b,r,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,axes]
  ring

theorem against_b (e : H) :
    2*⟪lift e,b⟫ = (e.1.val:ℝ)/2 + e.2.1.val := by
  simp (config := {decide := true}) [lift,a,b,r,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,axes]
  ring

theorem against_r (e : H) :
    2*⟪r,lift e⟫ = 2*(e.1.val:ℝ) + 3*e.2.2.val := by
  simp (config := {decide := true}) [lift,a,b,r,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,axes]
  ring

def h₁ : H := (1,0,0)
def h₂ : H := (0,1,0)
def radicalPoint : H := (0,0,1)

theorem lift_zero : lift 0 = 0 := by simp [lift]
theorem lift_a : lift h₁ = a := by
  simp only [lift,h₁,ZMod.val_one,ZMod.val_zero,Nat.cast_zero,Nat.cast_one,
    zero_smul,one_smul,add_zero]
theorem lift_b : lift h₂ = b := by
  simp only [lift,h₂,ZMod.val_one,ZMod.val_zero,Nat.cast_zero,Nat.cast_one,
    zero_smul,one_smul,add_zero,zero_add]
theorem lift_r : lift radicalPoint = r := by
  simp only [lift,radicalPoint,ZMod.val_one,ZMod.val_zero,Nat.cast_zero,Nat.cast_one,
    zero_smul,one_smul,zero_add]

theorem radical : lifts.radical = {0,radicalPoint} := by
  ext e
  rw [TwoLifts.mem_radical,mem_insert,mem_singleton]
  change (∀ f, integral (2*⟪lift e,lift f⟫)) ↔ _
  constructor
  · intro hh
    have ha := hh h₁
    have hb := hh h₂
    rw [lift_a,against_a] at ha
    rw [lift_b,against_b] at hb
    have h₀ : e.1 = 0 := by
      apply digit
      have h₁ : integral (e.2.1.val:ℝ) := ⟨(e.2.1.val:ℤ),by push_cast;rfl⟩
      simpa only [ZMod.val_zero,Nat.cast_zero,Nat.cast_ofNat,sub_zero,add_sub_cancel_right]
        using hb.sub h₁
    have h₀' : e.2.1 = 0 := by
      rw [h₀,ZMod.val_zero,Nat.cast_zero,mul_zero,zero_add] at ha
      apply digit
      have h₂ : integral (2*(e.2.2.val:ℝ)) := ⟨2*(e.2.2.val:ℤ),by push_cast;rfl⟩
      simpa only [ZMod.val_zero,Nat.cast_zero,Nat.cast_ofNat,sub_zero,add_sub_cancel_right]
        using ha.sub h₂
    rcases binary e.2.2 with h|h
    · exact Or.inl (Prod.ext h₀ (Prod.ext h₀' h))
    exact Or.inr (Prod.ext h₀ (Prod.ext h₀' h))
  rintro (rfl|rfl) f
  · exact ⟨0,by simp [lift_zero]⟩
  rw [lift_r,against_r]
  exact ⟨2*(f.1.val:ℤ)+3*f.2.2.val,by push_cast;rfl⟩

theorem radical_size : lifts.radical.card = 2 := by
  rw [radical,card_insert_of_notMem (by rw [mem_singleton];decide),card_singleton]

theorem r_norm : q r = 3/2 := by
  have hh := against_r radicalPoint
  rw [lift_r,real_inner_self_eq_norm_sq,← q] at hh
  norm_num [radicalPoint,show (1:Bin).val = 1 by decide] at hh
  linarith

theorem r_dot : ⟪basisVec 3,r⟫ = -1/2 := by
  simp (config := {decide := true}) [r,inner_add_right,real_inner_smul_right,axes]

def k₀ : Frequencies grid :=
  ⟨basisVec 3,by
    rintro _ ⟨z,rfl,_⟩
    exact ⟨dot (unitZ 3) z,iv_inner _ _⟩⟩

theorem allowed : k₀ ∈ Representatives.allowedSet lifts := by
  intro e h
  have he := (lifts.mem_radical _).mpr h
  rw [radical,mem_insert,mem_singleton] at he
  change integral (q (lift e)+⟪basisVec 3,lift e⟫)
  rcases he with rfl|rfl
  · exact ⟨0,by simp [lift_zero]⟩
  exact ⟨1,by rw [lift_r,r_norm,r_dot];norm_num⟩

end
end Leech24.PhaseTest
