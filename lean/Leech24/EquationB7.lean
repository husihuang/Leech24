import Leech24.ThreeProduct

/-!
# The parity-projected coefficient in (B7) counts all legal lifts
-/
namespace Leech24.Ternary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Counting
variable {p s d : ℕ} {h k : ℤ} {a b r z : ZVec} {N : Submodule ℤ Space} {c : code N}

open Polynomial

def combined (p : ℕ) (b : ZVec) (h : ℤ) :=
  productB p b 0 + C (character (tag b h)) * productB p b 1

/-- Twice the desired coefficient is used to keep all operations integral. -/
theorem equation_B7 (hp : family p) (hr : Reduced p b) (hs : s ≤ cutoff p)
    (hb : 2 ∣ tot b) (hsb : s = Frame.energy b + 4*p*d) (h : ℤ) :
    (combined p b h).coeff d = 2 * ((lifts p b h s).ncard : ℤ) := by
  let T := univ.filter fun u : Choice => 2 ∣ signB u - tag b h ∧ degreeB p b u = d
  have ht : (T : Set Choice) = {u | 2 ∣ signB u - tag b h ∧ degreeB p b u = d} := by
    ext u
    simp [T]
  have he := essential hr hp hs hb hsb h
  have hm : (lifts p b h s).ncard = T.card := by
    rw [← Set.ncard_coe_finset,ht,← he.image_eq,Set.ncard_image_of_injOn he.injOn]
  rw [combined,coeff_add,coeff_C_mul,coeffB,coeffB,mul_sum,← sum_add_distrib,hm]
  unfold T
  rw [← sum_boole,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hq : d = degreeB p b u
  · simp only [hq,if_true,and_true,split_sign]
  simp [hq,Ne.symm hq]

theorem bridge_B6 (hp : family p) (hs : s ≤ cutoff p)
    (hr : ∀ i, 2*(p:ℤ) ∣ b i - residue p k r c.val i) :
    (lifts p b (height c) s).ncard = (allowed p k r c s).card := by
  have he : lifts p b (height c) s = ↑(allowed p k r c s) := by
    ext a
    rw [mem_coe,allowed_mem (small hp) hs]
    have ht : (∀ i, 2*(p:ℤ) ∣ a i - b i) ↔ CoordOK p k r c.val a := by
      constructor
      · intro ha i
        simpa only [sub_add_sub_cancel] using dvd_add (ha i) (hr i)
      intro ha i
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (ha i) (hr i)
    simp only [lifts,Set.mem_setOf_eq,Legal,ht,and_assoc]
  rw [he,Set.ncard_coe_finset]

theorem agreement (hN : ExactGrid N) (hp : family p) (hr : Reduced p b) (hs : s ≤ cutoff p)
    (hb : 2 ∣ tot b) (hsb : s = Frame.energy b + 4*p*d)
    (hz : ∀ i, 2*(p:ℤ) ∣ b i - residue p k r c.val i) :
    ((combined p b (height c)).coeff d : ℂ) = 2 * (projected p k r c).coeff s := by
  rw [equation_B7 hp hr hs hb hsb,bridge_B6 hp hs hz,hN.projected_count]
  push_cast
  rfl

end
end Leech24.Ternary
