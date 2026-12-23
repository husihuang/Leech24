import Leech24.ThreeBlocks

/-!
# Positivity of products of block tests, including signed rows
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C : BCode}

def Char (f : C → ℝ) : Prop := ∀ c d, f (c+d) = f c*f d

def PositiveTests (f : C → ℝ) : Prop :=
  ∀ g : C → ℝ, Char g → 0 ≤ ∑ c : C, g c*f c

theorem Char.mul {f g : C → ℝ} (hf : Char f) (hg : Char g) :
    Char (fun c => f c*g c) := by
  intro c d
  dsimp only
  rw [hf,hg]
  ring

theorem Char.one : Char (fun _ : C => (1:ℝ)) := fun _ _ => (one_mul _).symm

theorem Char.positive {f : C → ℝ} (hf : Char f) : PositiveTests f :=
  fun _ hg => real_char_nonneg _ (hg.mul hf)

theorem PositiveTests.sum {f : C → ℝ} (hf : PositiveTests f) : 0 ≤ ∑ c, f c := by
  simpa only [one_mul] using hf _ Char.one

theorem extend_tests {f : C → ℝ} (hf : PositiveTests f) (s : Finset Ax) (j : ℕ) :
    PositiveTests (fun c : C => f c * blockK s j c.val) := by
  intro g hg
  simp only [blockK,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun t _ => ?_
  have ht : Char (fun c : C => bchar t c.val) := fun x y => bchar_add t x.val y.val
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hf _ (hg.mul ht)

theorem triple_positive (C : BCode) (D : Parts) (j : Trip) :
    0 ≤ ∑ c : C, kr D.sizes.1 (D.weights c.val).1 j.1 *
      kr D.sizes.2.1 (D.weights c.val).2.1 j.2.1 *
      kr D.sizes.2.2 (D.weights c.val).2.2 j.2.2 := by
  have ht := (extend_tests (extend_tests (extend_tests
    (Char.one (C := C)).positive D.A j.1) D.B j.2.1) D.C j.2.2).sum
  simp only [one_mul] at ht
  apply (Int.cast_nonneg (R := ℝ)).mp
  simp only [Int.cast_sum,Int.cast_mul,Parts.weights,Parts.sizes,kr_cast]
  exact ht

theorem whole_positive (C : BCode) (j : ℕ) :
    0 ≤ ∑ c : C, kr 24 (supp c.val).card j := by
  have ht := (extend_tests (Char.one (C := C)).positive Finset.univ j).sum
  apply (Int.cast_nonneg (R := ℝ)).mp
  rw [Int.cast_sum]
  have he (c : C) : (kr 24 (supp c.val).card j : ℝ) = blockK Finset.univ j c.val := by
    simpa [width,Ax] using kr_cast Finset.univ c.val j
  simp only [he]
  simpa only [one_mul] using ht

end
end Leech24.Frame
