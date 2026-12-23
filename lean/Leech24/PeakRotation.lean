import Leech24.FourSlots

/-!
# A coordinate maximum bounds the sum of any four magnitudes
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


def Peak (x : Space) (s : ℝ) := ∀ g : Aut, ∀ i, |g.val x i| ≤ s

theorem Peak.image (h : Peak x s) (g : Aut) : Peak (g.val x) s :=
  fun f i => h (f*g) i

theorem peak_exists (x : Space) : ∃ (g : Aut) (i : Ax), Peak (g.val x) |g.val x i| := by
  obtain ⟨p,_,hp⟩ := (univ : Finset (Aut × Ax)).exists_max_image
    (fun p => |p.1.val x p.2|) univ_nonempty
  exact ⟨p.1,p.2,fun f j => hp (f*p.1,j) (mem_univ _)⟩

def reflected : Aut := ⟨U,U_mem⟩

theorem finite_four (f : Fin 4 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  simp [Fin.sum_univ_succ]

theorem Peak.four (h : Peak x s) (hp : Function.Injective p) :
    |x (p 0)| + |x (p 1)| + |x (p 2)| + |x (p 3)| ≤ 2*s := by
  let f := fun i : Fin 4 => if i=0 then -|x (p i)| else |x (p i)|
  obtain ⟨g,hg⟩ := align hp x f (by intro i; unfold f; split <;> simp)
  have hu := ((h.image g).image reflected) 1 0
  change |U (g.val x) (seat 0 0)| ≤ s at hu
  rw [U_first,finite_four,hg,hg,hg,hg] at hu
  norm_num [f,show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide] at hu
  linarith only [(le_abs_self _).trans hu]

theorem Peak.four_vec (h : Peak x s)
    (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) :
    |x i| + |x j| + |x l| + |x m| ≤ 2*s := by
  let p : Fin 4 → Ax := ![i,j,l,m]
  have hp : Function.Injective p := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [p,hij,hil,him,hjl,hjm,hlm,hij.symm,hil.symm,him.symm,hjl.symm,hjm.symm,hlm.symm]
  exact h.four hp

end
end Leech24.Symmetry
