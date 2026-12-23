import Leech24.GolayMatrix

/-!
# Two blocks of twelve coordinates and the systematic map
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Standard
open Matrix
open scoped Matrix

def assemble (x y : Block) : Word := Fin.append x y
def left (c : Word) : Block := fun i => c (Fin.castAdd 12 i)
def right (c : Word) : Block := fun i => c (Fin.natAdd 12 i)

@[simp] theorem left_assemble (x y : Block) : left (assemble x y) = x :=
  funext (Fin.append_left _ _)
@[simp] theorem right_assemble (x y : Block) : right (assemble x y) = y :=
  funext (Fin.append_right _ _)

theorem sides {c d : Word} (h : left c = left d) (k : right c = right d) : c = d :=
  funext (Fin.addCases (m := 12) (n := 12) (motive := fun i => c i = d i)
    (fun i => congrFun h i) (fun i => congrFun k i))

theorem block_sum (v : Block) :
    ∑ i, ((v i).val:ℤ) = (mass v : ℤ) := by
  have he i : ((v i).val:ℤ) = if v i ≠ 0 then 1 else 0 :=
    (by decide : ∀ t : ZMod 2, (t.val:ℤ) = if t ≠ 0 then 1 else 0) (v i)
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,mass,blockSupp]

theorem wt_split (c : Word) : wt c = (mass (left c):ℤ) + (mass (right c):ℤ) := by
  rw [wt,tot_eq,Fin.sum_univ_add (a := 12) (b := 12)]
  exact congrArg₂ (· + ·) (block_sum _) (block_sum _)

theorem binary_dot (c d : Word) :
    (meet c d : ZMod 2) = (left c ⬝ᵥ left d) + (right c ⬝ᵥ right d) := by
  unfold meet dot
  rw [Int.cast_sum]
  simp only [Int.cast_mul,show ∀ (x : Word) i, (bits x i : ZMod 2) = x i from
    fun x i => congrFun (red_bits x) i]
  rw [Fin.sum_univ_add (a := 12) (b := 12)]
  rfl

def gen : Block →ₗ[ZMod 2] Word where
  toFun x := assemble x (x ᵥ* mat)
  map_add' x y := by
    apply sides
    · change left (assemble _ _) = left (assemble _ _) + left (assemble _ _)
      simp
    · change right (assemble _ _) = right (assemble _ _) + right (assemble _ _)
      simp [add_vecMul]
  map_smul' s x := by
    rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s with h|h
    · rw [h,zero_smul,zero_vecMul,RingHom.id_apply,zero_smul]
      exact sides (left_assemble _ _) (right_assemble _ _)
    · simp [h]

def starCode := LinearMap.range gen

@[simp] theorem left_gen (x : Block) : left (gen x) = x := left_assemble _ _
@[simp] theorem right_gen (x : Block) : right (gen x) = x ᵥ* mat := right_assemble _ _

theorem gen_inj : Function.Injective gen := Function.LeftInverse.injective left_gen

theorem orth (x y : Block) : 2 ∣ meet (gen x) (gen y) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [binary_dot,left_gen,left_gen,right_gen,right_gen,← mulVec_transpose _ y,
    dotProduct_mulVec,vecMul_vecMul,inverse,vecMul_one]
  exact (by decide : ∀ x : ZMod 2, x+x = 0) _

theorem star_one : (1:Word) ∈ starCode := by
  refine ⟨1,sides ?_ ?_⟩
  · rw [left_gen]; rfl
  · rw [right_gen,all_vec]; rfl

end Standard

end
end Leech24.Frame
