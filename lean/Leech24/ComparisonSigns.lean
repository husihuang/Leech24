import Leech24.ComparisonBlocks

/-!
# Signed totals and absolute-value profiles for the three multipliers
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

def multiplier (k : Fin 3) : ℤ := (k.val:ℤ)+1

def eval3 (x : Four) (g : ℤ → ℤ) :=
  x.a*g 0 + x.b*g (-1) + x.c*g 2 + x.d*g 3

def eval7 (k : Fin 3) (x : Six) (g : ℤ → ℤ) :=
  x.a*g (if k = 1 then 1 else -1) +
  x.b*g (if k = 0 then 2 else -2) +
  x.c*g (-3) + x.d*g 4 +
  x.e*g (if k = 0 then -5 else 5) +
  x.f*g (if k = 1 then -6 else 6)

def hist3 (B : ZVec) : Four := ⟨many B 0,many B 1,many B 2,many B 3⟩
def hist7 (B : ZVec) : Six := ⟨many B 1,many B 2,many B 3,many B 4,many B 5,many B 6⟩

theorem marks3 (x : Four) (g : ℤ → ℤ) : marks 3 1 (input3 x) g = eval3 x g := by
  norm_num [marks,input3,partValue,shiftLabel,center,eval3]
  ring

theorem marks7 (k : Fin 3) (x : Six) (g : ℤ → ℤ) :
    marks 7 (multiplier k) (input7 k x) g = eval7 k x g := by
  fin_cases k <;> norm_num [marks,multiplier,input7,partValue,shiftLabel,center,eval7,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> ring

variable {x : Six} {y : Four} {m : Fin 3}

theorem tot3 (he : Realized 3 1 (input3 y) B) : tot B = eval3 y id :=
  (he id).trans (marks3 y id)

theorem tot7 (he : Realized 7 (multiplier m) (input7 m x) B) :
    tot B = eval7 m x id := (he id).trans (marks7 m x id)

theorem even3 (he : Realized 3 1 (input3 y) B) (hw : 2 ∣ y.odd) : 2 ∣ tot B := by
  rw [tot3 he]
  unfold Four.odd at hw
  simp only [eval3,id_eq,mul_zero,mul_neg,mul_one]
  omega

theorem even7 (he : Realized 7 (multiplier m) (input7 m x) B) (hw : 2 ∣ x.odd) :
    2 ∣ tot B := by
  rw [tot7 he]
  unfold Six.odd at hw
  simp only [eval7,id_eq]
  split_ifs <;> omega

theorem many_sum (B : ZVec) (j : ℕ) :
    (many B j:ℤ) = ∑ i, if (B i).natAbs = j then (1:ℤ) else 0 := by
  simp [many,radiusAt]

theorem hist3_eq (he : Realized 3 1 (input3 y) B) : hist3 B = y := by
  have ht (k : ℕ) : (many B k:ℤ) = eval3 y (fun a => if a.natAbs = k then 1 else 0) :=
    (many_sum _ _).trans ((he (fun a => if a.natAbs = k then 1 else 0)).trans (marks3 _ _))
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  norm_num [eval3] at h0 h1 h2 h3
  rw [hist3,h0,h1,h2,h3]

theorem hist7_eq (he : Realized 7 (multiplier m) (input7 m x) B) : hist7 B = x := by
  have ht (k : ℕ) : (many B k:ℤ) =
      x.a*(if 1 = k then 1 else 0) + x.b*(if 2 = k then 1 else 0) +
      x.c*(if 3 = k then 1 else 0) + x.d*(if 4 = k then 1 else 0) +
      x.e*(if 5 = k then 1 else 0) + x.f*(if 6 = k then 1 else 0) := by
    rw [many_sum,he (fun a => if a.natAbs = k then 1 else 0),marks7]
    unfold eval7
    by_cases h₀ : m = 0 <;> by_cases h₁ : m = 1 <;> norm_num [h₀,h₁]
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  have h4 := ht 4
  have h5 := ht 5
  have h6 := ht 6
  norm_num at h1 h2 h3 h4 h5 h6
  rw [hist7,h1,h2,h3,h4,h5,h6]

theorem in_support (B : ZVec) (P : ℤ → Prop) [DecidablePred P]
    (ht : (∑ i, if P (B i) then (0:ℤ) else 1) = 0) : ∀ i, P (B i) := by
  intro i
  by_contra hi
  have hh := single_le_sum (s := univ) (f := fun j => if P (B j) then (0:ℤ) else 1)
    (fun _ _ => by dsimp only;split <;> norm_num) (mem_univ i)
  dsimp only at hh
  rw [ht,if_neg hi] at hh
  norm_num at hh

theorem bounded3 (he : Realized 3 1 (input3 y) B) : Reduced 3 B := by
  apply in_support B (fun z => -(3:ℤ) < z ∧ z ≤ 3)
  rw [he (fun z => if -(3:ℤ) < z ∧ z ≤ 3 then 0 else 1),marks3]
  norm_num [eval3]

theorem bounded7 (he : Realized 7 (multiplier m) (input7 m x) B) : Seven B := by
  apply in_support B (fun z => 1 ≤ z.natAbs ∧ z.natAbs ≤ 6)
  rw [he (fun z => if 1 ≤ z.natAbs ∧ z.natAbs ≤ 6 then 0 else 1),marks7]
  unfold eval7
  by_cases h₀ : m = 0 <;> by_cases h₁ : m = 1 <;> norm_num [h₀,h₁]

end
end Leech24.Comparison
