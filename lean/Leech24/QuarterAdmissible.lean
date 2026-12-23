import Leech24.QuadraticMass
import Leech24.Frobenius

/-!
# The exact quadratic acceptance predicate for all nearest lifts
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {d : Word}

def quadFlip (d : Word) (x : code N) := parityE x + (meet d x.val : ZMod 2)
def accepted (N : Submodule ℤ Space) (d : Word) :=
  Finset.univ.filter fun x : code N => quadFlip d x = 0

theorem accepted_mass (hN : ExactGrid N) (d : Word) :
    Nat.card (code N) ≤ 4 * (accepted N d).card := by
  refine quadratic_mass _ (fun x t : code N => (meet x.val t.val : ZMod 2))
    (fun x u t => meet_mod_add _ _ _) ?_
  intro x t
  simp only [quadFlip,hN.offset_add,Submodule.coe_add,meet_add_mod]
  ring

theorem accepted_iff (hN : ExactGrid N) (hd : quarter d ∈ N) (x : code N) :
    x ∈ accepted N d ↔ quarter (d+x.val) ∈ N := by
  have he : quarter (d+x.val) ∈ N ↔ quarter d - quarter (d+x.val) ∈ N := by
    exact ⟨fun h => N.sub_mem hd h, fun h => by simpa using N.sub_mem hd h⟩
  rw [he,quarter_flip,sub_eq_add_neg,← map_neg,hN.offset_mod,map_neg,Int.cast_neg,
    accepted,Finset.mem_filter,and_iff_right (Finset.mem_univ x),quadFlip,
    ← eq_neg_iff_add_eq_zero,eq_comm]
  rfl

theorem quarter_word (hd : quarter d ∈ N) : (1 : Word) ∈ code N := by
  refine mem_code.mpr ⟨-bits d,?_⟩
  rw [map_neg,← sub_eq_add_neg,← quarter_double]
  exact N.add_mem hd hd

def score (c : Word) : ℝ := 24 - 2*(wt c:ℝ)
def spin (c : Word) (i : Ax) : ℝ := 1-2*(bits c i:ℝ)

theorem spin_mul (c d : Word) (i : Ax) : spin (c+d) i = spin c i*spin d i := by
  have he := congrFun (bits_add c d) i
  simp only [Pi.add_apply,carry] at he
  have ht : (bits (c+d) i:ℝ) + ((bits c i:ℝ)*bits d i+bits c i*bits d i) =
      (bits c i:ℝ)+bits d i := by exact_mod_cast he
  unfold spin
  linarith

theorem spin_sum (c : Word) : ∑ i, spin c i = score c := by
  simp [spin,score,wt,tot_eq,Finset.sum_sub_distrib,Finset.mul_sum,Ax]

theorem quarter_inner (c d : Word) :
    ⟪quarter c,quarter d⟫ = score (c+d)/16 := by
  rw [coords_inner,← spin_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quarter_at,quarter_at,spin_mul]
  unfold spin
  ring

theorem score_complement (c : Word) : score (c+1) = -score c := by
  have he : (wt (c+1):ℝ) + wt c = 24 := by
    rw [wt_card,wt_card]
    exact_mod_cast support_complement c
  unfold score
  linarith

theorem score_gap (hm : DistanceEight N) (ho : (1:Word) ∈ code N)
    {c : Word} (hc : c ∈ code N) (h₀ : c ≠ 0) (h₁ : c ≠ 1) : (score c)^2 ≤ 64 := by
  have ha : (8:ℝ) ≤ wt c := by exact_mod_cast hm _ hc h₀
  have hb : (8:ℝ) ≤ wt (c+1) := by
    exact_mod_cast hm _ ((code N).add_mem hc ho) (mt add_inj_zero.mp h₁)
  have hh := score_complement c
  unfold score at *
  nlinarith [mul_nonneg (show 0 ≤ 16-(wt c:ℝ) by linarith) (sub_nonneg.mpr ha)]

end
end Leech24.Frame
