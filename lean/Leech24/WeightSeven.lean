import Leech24.AffineMoments

/-!
# At least twenty-four weight-seven words in a distant odd coset
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def seven (N : Submodule ℤ Space) (a : Word) :=
  Finset.univ.filter (fun c : code N => wt (a+c.val) = 7)

theorem wt_complement (c : Word) : wt (c+1) + wt c = 24 := by
  rw [wt_card,wt_card]
  exact_mod_cast support_complement c

theorem seven_eval (c : Word) (hlo : 7 ≤ wt c) (hhi : 7 ≤ wt (c+1))
    (ho : Odd (wt c)) :
    affinePoly c = 6144 * ((if wt c = 7 then (1:ℝ) else 0) +
      (if wt (c+1) = 7 then 1 else 0)) := by
  have h : wt (c+1) = 24 - wt c := by linarith [wt_complement c]
  rw [Int.odd_iff] at ho
  have hh : wt c = 7 ∨ wt c = 9 ∨ wt c = 11 ∨ wt c = 13 ∨ wt c = 15 ∨ wt c = 17 := by
    omega
  rw [h]
  rcases hh with h|h|h|h|h|h <;> norm_num [affinePoly,score,h]

variable {N : Submodule ℤ Space}

theorem seven_card (hm : DistanceEight N) (ho : (1:Word) ∈ code N)
    (hc : 1024 ≤ Nat.card (code N)) (a : Word)
    (hl : ∀ c : code N, 7 ≤ wt (a+c.val)) (hd : ∀ c : code N, Odd (wt (a+c.val))) :
    24 ≤ (seven N a).card := by
  let o : code N := ⟨1,ho⟩
  let f (c : code N) : ℝ := if wt (a+c.val) = 7 then 1 else 0
  have hf (c : code N) : affinePoly (a+c.val) = 6144 * (f c + f (c+o)) := by
    have he : a+(c+o).val = a+c.val+1 := (add_assoc a c.val 1).symm
    unfold f
    rw [he]
    exact seven_eval _ (hl c) (he ▸ hl (c+o)) (hd c)
  have he : ∑ c : code N, f (c+o) = ∑ c : code N, f c := Equiv.sum_comp (Equiv.addRight o) f
  have hs := affine_moment_lower hm ho hc a
  simp only [hf,← Finset.mul_sum,Finset.sum_add_distrib,he] at hs
  have hn : ∑ c : code N, f c = ((seven N a).card : ℝ) := by
    rw [show f = fun c : code N => if wt (a+c.val) = 7 then (1:ℝ) else 0 from rfl,
      Finset.sum_boole]
    rfl
  rw [hn] at hs
  exact_mod_cast (show (24:ℝ) ≤ (seven N a).card by linarith)

end
end Leech24.Frame
