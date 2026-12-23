import Leech24.PeakRotation

/-!
# A second tetrad rules out the exceptional numerator profile
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Finset
open Matrix
open scoped Matrix
open Real (sqrt)
variable {i j l m : Ax} {x y : Space} {p : Fin 4 → Ax} {z : ZVec}
  {g : Aut} {s : ℝ}


theorem Peak.no_triple (h : Peak x 6) (hq : q x = 64)
    (h₁ : x 1 = 4) (h₂ : x 2 = 4) (h₃ : x 3 = 4) : False := by
  have hz (i : Ax) (ha : i ≠ 1) (hb : i ≠ 2) (hc : i ≠ 3) : x i = 0 := by
    have he := h.four_vec ha hb hc (by decide) (by decide) (by decide)
    rw [h₁,h₂,h₃] at he
    norm_num at he
    exact abs_nonpos_iff.mp (by linarith only [he])
  have he (i : Ax) : x i ^ 2 =
      (if i=1 then 16 else 0) + (if i=2 then 16 else 0) + (if i=3 then 16 else 0) := by
    by_cases ha : i = 1
    · subst i; norm_num [h₁,show (1:Ax) ≠ 2 by decide,show (1:Ax) ≠ 3 by decide]
    by_cases hb : i = 2
    · subst i; norm_num [h₂,show (2:Ax) ≠ 1 by decide,show (2:Ax) ≠ 3 by decide]
    by_cases hc : i = 3
    · subst i; norm_num [h₃,show (3:Ax) ≠ 1 by decide,show (3:Ax) ≠ 2 by decide]
    simp [ha,hb,hc,hz i ha hb hc]
  rw [q_coord] at hq
  norm_num [he,sum_add_distrib] at hq

theorem Peak.no_six (h : Peak x 6) (hq : q x = 64) (hp : Function.Injective p)
    (h₀ : |x (p 0)| = 6) (h₁ : |x (p 1)| = 2) (h₂ : |x (p 2)| = 2) (h₃ : |x (p 3)| = 2) :
    False := by
  let f : Fin 4 → ℝ := fun i => if i=0 then 6 else 2
  have hh (i) : |x (p i)| = |f i| := by
    fin_cases i <;> norm_num [f] <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  obtain ⟨g,hg⟩ := align hp x f hh
  let y := g.val x
  have hs : ∑ i, y (seat 0 i) = 12 := by
    simp only [y,hg]
    norm_num [finite_four,f,show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide]
  have ht (i : Fin 4) (hi : i ≠ 0) : U y (seat 0 i) = 4 := by
    rw [U_first,hs,show y (seat 0 i) = f i from hg i]
    norm_num [f,hi]
  have he : q (U y) = 64 := (iso_q _ _).trans ((iso_q _ _).trans hq)
  exact ((h.image g).image reflected).no_triple he
    (ht 1 (by decide)) (ht 2 (by decide)) (ht 3 (by decide))

end
end Leech24.Symmetry
