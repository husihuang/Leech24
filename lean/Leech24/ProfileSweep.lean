import Leech24.ProfileDecisions
import Leech24.ProfileInputs
import Leech24.LiftTotals

/-!
# Summing the comparison over the original signs and all three multipliers
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

theorem bit_pair (z : ℤ) (f : ℕ → ℕ) :
    f (choiceBit z 0) + f (choiceBit z 1) = f 0 + f 1 := by
  have he : (choiceBit z 0 = 0 ∧ choiceBit z 1 = 1) ∨
      (choiceBit z 0 = 1 ∧ choiceBit z 1 = 0) := by unfold choiceBit;omega
  rcases he with h|h <;> rw [h.1,h.2]
  exact add_comm _ _

theorem zero3 (x : Four) (hw : x.odd = 0) : choiceBit (eval3 x id) 0 = x.c%2 := by
  unfold Four.odd at hw
  simp only [choiceBit,eval3,id_eq]
  omega

theorem zero7 (k : Fin 3) (x : Six) (hw : x.odd = 0) :
    choiceBit (eval7 k x id) 0 = (x.b+x.f)%2 := by
  unfold Six.odd at hw
  simp only [choiceBit,eval7,id_eq]
  split_ifs <;> omega

def contribution3 (g : ℕ → ℕ) (x : Four) :=
  if (input3 x).sizes.2.1 = 0 then 0
  else if x.odd = 0 then g (out3 x 0) else g (out3 x 0) + g (out3 x 1)

def contribution7 (g : ℕ → ℕ) (j : Fin 3) (x : Six) :=
  if x.odd = 0 then g (out7 j x 0) else g (out7 j x 0) + g (out7 j x 1)

def sweep3 (g : ℕ → ℕ) (w : ℕ) :=
  ∑ a ∈ range (24-w+1), ∑ b ∈ range (w+1), contribution3 g (four w a b)

def sweep7 (g : ℕ → ℕ) (j : Fin 3) (w : ℕ) :=
  ∑ a ∈ range (w+1), ∑ c ∈ range (w-a+1), ∑ b ∈ range (24-w+1),
    ∑ d ∈ range (24-w-b+1), contribution7 g j (six w a c b d)

theorem sweep3_eq (g : ℕ → ℕ) (w : ℕ) : sweep3 g w = test3 w g := by
  simp only [sweep3,test3,cases3,upto_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
  have hw : (four w a b).odd = w := four_weight (Nat.le_of_lt_succ (mem_range.mp hb))
  rw [contribution3,(preserved3 _).2.2.2,hw]
  simp only [four,add_comm (24-w-a) b]
  split
  · rfl
  split
  next h =>
    unfold out3
    have h0 := zero3 _ (hw.trans h)
    unfold four at h0
    rw [h0]
  exact bit_pair (eval3 (four w a b) id) (fun t => g (at3 a b (24-w-a) (w-b) t))

theorem sweep7_eq (g : ℕ → ℕ) (j : Fin 3) (w : ℕ) : sweep7 g j w = test7 w g := by
  simp only [sweep7,test7,cases7,upto_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun c hc =>
    sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  have hw : (six w a c b d).odd = w := six_weight
    (Nat.le_of_lt_succ (mem_range.mp ha)) (Nat.le_of_lt_succ (mem_range.mp hc))
  rw [contribution7,hw]
  split
  next h =>
    unfold out7
    rw [zero7 _ _ (hw.trans h)]
    rfl
  exact bit_pair (eval7 j (six w a c b d) id)
    (fun t => g (at7 a b c d (w-a-c) (24-w-b-d) t))

def direct3 (g : ℕ → ℕ) := ∑ w ∈ wordWeights, sweep3 g w
def direct7 (g : ℕ → ℕ) := ∑ k : Fin 3, ∑ w ∈ wordWeights, sweep7 g k w

theorem direct3_eq : direct3 = count3 := by
  funext g
  simp only [direct3,count3,weights_sum,sweep3_eq]

theorem direct7_eq : direct7 = count7 := by
  funext g
  simp only [direct7,count7,weights_sum,sweep7_eq,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id]

theorem table_B4_inputs :
    totals direct3 = (2280,244,2036,3) ∧
    totals direct7 = (292917,28854,264063,8814) := by
  rw [direct3_eq,direct7_eq]
  exact table_B4

end
end Leech24.Comparison
