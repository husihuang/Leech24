import Leech24.TraceElimination

/-!
# The residual vanishes on repeated axes and their full automorphism orbits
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

def freeze (R : Mult I) (s : Finset I) (z : Space) : Mult ↥(sᶜ) :=
  MultilinearMap.mk' (fun v => R (fill s v z))
    (by intro v j x y; simp only [fill_update,MultilinearMap.map_update_add])
    (by intro v j t x; simp only [fill_update,MultilinearMap.map_update_smul])

theorem Reduced.freeze_zero (hr : Reduced R) (hn : Fintype.card I = 8) (hs : s.card = 2)
    (i : Ax) : freeze R s (basisVec i) = 0 := by
  apply entries_zero
  intro d
  change R (fill s (fun t => basisVec (d t)) (basisVec i)) = 0
  rw [fill_map basisVec]
  exact hr.fill_zero hn hs d i

theorem Reduced.same_axis (hr : Reduced R) (hn : Fintype.card I = 8)
    (ha : a ≠ b) (v : I → Space) (i : Ax) (he : v a = basisVec i)
    (hf : v b = basisVec i) : R v = 0 := by
  let t : Finset I := {a,b}
  have hs := hr.freeze_zero hn (show t.card = 2 from card_eq_two.mpr ⟨a,b,ha,rfl⟩) i
  have hx := MultilinearMap.congr_fun hs (fun x => v x.val)
  change R (fill t (fun x => v x.val) (basisVec i)) = 0 at hx
  rwa [fill_recovers t v _ (by
    intro u hu
    simp only [t,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption)] at hx

omit [DecidableEq I] in
theorem Reduced.on_orbit (hr : Reduced R) (hn : Fintype.card I = 8)
    (ha : a ≠ b) (v : I → Space) (hg : g ∈ group24) (i : Ax)
    (he : v a = g (basisVec i)) (hf : v b = g (basisVec i)) : R v = 0 := by
  have hh := hr.same_axis hn ha (fun t => g.symm (v t)) i (by simp [he]) (by simp [hf])
  rw [← hr.1 g hg] at hh
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hh

end
end Leech24.Symmetry
