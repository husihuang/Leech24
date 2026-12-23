import Leech24.SingletonRule

/-!
# Two tests determine every fourth-order coefficient of the exchangeable law
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {g : Aut} {H : Bil} {A B C D : ℝ}

def difference (f : Ax → Ax → Ax → Ax → ℝ) (i j : Ax) :=
  f i i i i + f j j j j + 6*f i i j j - 4*f i i i j - 4*f j j j i

theorem degree4_zero (f : Ax → Ax → Ax → Ax → ℝ)
    (h : ∀ (e : Equiv.Perm Ax) i j l t, f (e i) (e j) (e l) (e t) = f i j l t)
    (ha : ∀ i j l t, f i j l t = f j i l t) (hb : ∀ i j l t, f i j l t = f i l j t)
    (hc : ∀ i j l t, f i j l t = f i j t l)
    (hz : ∀ i j l, ∑ t, f i j l t = 0) (hd : ∀ i, f i i i i = 0)
    (he : ∀ i j, i ≠ j → difference f i j = 0)
    (i j l t : Ax) : f i j l t = 0 := by
  have hu (i j : Ax) : f i i i j = 0 :=
    degree2_zero (fun i j => f i i i j) (fun e i j => h e i i i j) (fun i => hz i i i) hd i j
  have hv (i j : Ax) : f i i j j = 0 := by
    by_cases eq : i = j
    · rw [eq,hd]
    have he' := he i j eq
    rw [difference,hd,hd,hu,hu] at he'
    linarith only [he']
  have hw (i j l : Ax) : f i i j l = 0 := by
    apply singleton_rule {i,j} _ (hz i i j) _ _ l
    · intro e he l
      simpa only [he i (by simp),he j (by simp)] using h e i i j l
    intro a hmem
    simp only [mem_insert,mem_singleton] at hmem
    rcases hmem with rfl|rfl
    · rw [hc,hu]
    apply hv
  apply singleton_rule {i,j,l} _ (hz i j l) _ _ t
  · intro e he t
    simpa only [he i (by simp),he j (by simp),he l (by simp)] using h e i j l t
  intro a hmem
  simp only [mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl
  · rw [hc,hb,hw]
  · rw [hc,ha,hb,hw]
  rw [hb,ha,hc,hb,hw]

end
end Leech24.Symmetry
