import Leech24.CoordinateTrace

/-!
# Partial contraction of invariant tensors in two arbitrary slots
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

open Function
variable [DecidableEq I] {s : Finset I}

def contract (R : Mult I) (s : Finset I) : Mult ↥(sᶜ) :=
  MultilinearMap.mk' (fun v => ∑ i, R (fill s v (basisVec i)))
    (by
      intro v j x y
      simp only [fill_update,MultilinearMap.map_update_add,sum_add_distrib])
    (by
      intro v j t x
      simp only [fill_update,MultilinearMap.map_update_smul,smul_sum])

theorem contract_eq (R : Mult I) (s : Finset I) (v : ↥(sᶜ) → Space) :
    contract R s v = ∑ i, R (fill s v (basisVec i)) := rfl

theorem contract_entry (R : Mult I) (s : Finset I) (d : ↥(sᶜ) → Ax) :
    entry (contract R s) d = ∑ i, entry R (fill s d i) := by
  simp only [entry,contract_eq,fill_map basisVec]

theorem fill_pair (s : Finset I) (v : ↥(sᶜ) → Space) (h : s = {a,b}) (z : Space) :
    fill s v z = update (update (fill s v 0) a z) b z := by
  funext i
  by_cases hi : i ∈ s
  · rw [fill_in hi]
    rw [h,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [update_apply]
  have he := mem_compl.mpr hi
  rw [h,mem_insert,mem_singleton,not_or] at hi
  rw [update_of_ne hi.2,update_of_ne hi.1,fill_out he,fill_out he]

theorem Stable.contracts (hr : Stable R) (h : s.card = 2) : Stable (contract R s) := by
  intro g hg v
  let u (j : ↥(sᶜ)) := g (v j)
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp h
  have equ : (∑ i, R (fill s u (g (basisVec i)))) = ∑ i, R (fill s u (basisVec i)) := by
    have hh := two_trace R (fill s u 0) hab g
    exact (sum_congr rfl (fun i _ => congrArg R (fill_pair s u hs (g (basisVec i))))).trans
      (hh.trans (sum_congr rfl fun i _ => congrArg R (fill_pair s u hs (basisVec i)).symm))
  change contract R s u = _
  rw [contract_eq,contract_eq,← equ]
  simp only [u,fill_map (fun x => g x)]
  exact sum_congr rfl (fun _ _ => hr g hg _)

end
end Leech24.Symmetry
