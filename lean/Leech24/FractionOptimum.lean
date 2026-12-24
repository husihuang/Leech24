import Leech24.FractionCheck
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Sharp optimum of the relaxation and the conditional row (B9)
-/
namespace Leech24.Shortened.Example
noncomputable section
open scoped Classical

open Frame

structure Masses where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def X (M : Masses) := 1+M.a+M.b+M.c+M.d
def weight (M : Masses) := 8*(M.a+M.b)+10*(M.c+M.d)

def moment (M : Masses) (r : ℕ → ℕ → ℤ) :=
  (r 0 0:ℝ)+M.a*r 8 0+M.b*r 8 1+M.c*r 10 0+M.d*r 10 1

structure Feasible (M : Masses) : Prop where
  nn : 0 ≤ M.a ∧ 0 ≤ M.b ∧ 0 ≤ M.c ∧ 0 ≤ M.d
  balance : 2*weight M = 15*X M
  cap : ∀ s : Fin 65, moment M (fun w h => entry w h s) ≤ (layerLimit 3 s:ℝ)
  positive : ∀ i j : Fin 2, ∀ r : Fin 16, 0 ≤ moment M (χ i j r)

def witness : Masses := ⟨3,4,4/5,4/5⟩

theorem feasible : Feasible witness := by
  refine ⟨by norm_num [witness],by norm_num [witness,weight,X],?_,?_⟩
  · intro s
    have he : (5:ℝ)*entry 0 0 s+15*entry 8 0 s+20*entry 8 1 s+
        4*entry 10 0 s+4*entry 10 1 s ≤ 5*(layerLimit 3 s:ℝ) := by
      exact_mod_cast capacity_test s
    unfold moment witness
    dsimp only
    linarith only [he]
  intro i j r
  have he : (0:ℝ) ≤ 5*χ i j r 0 0+15*χ i j r 8 0+20*χ i j r 8 1+
      4*χ i j r 10 0+4*χ i j r 10 1 := by exact_mod_cast positivity_test i j r
  unfold moment witness
  dsimp only
  linarith only [he]

theorem upper {M : Masses} (hm : Feasible M) : X M ≤ 48/5 := by
  have hc : moment M (fun w h => entry w h 48) ≤ (layerLimit 3 48:ℝ) :=
    hm.cap (⟨48,by decide⟩ : Fin 65)
  have h₁ : 0 ≤ moment M (χ 1 0 0) := hm.positive 1 0 0
  have h₂ : 0 ≤ moment M (χ 1 1 0) := hm.positive 1 1 0
  obtain ⟨u,v,w,x,y⟩ := used_column
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := used_chars
  rw [moment,u,v,w,x,y,capacities.1] at hc
  rw [moment,a,b,c,d,e] at h₁
  rw [moment,f,g,h,i,j] at h₂
  have ht := hm.balance
  norm_num at hc h₁ h₂
  unfold X weight at *
  linarith only [hc,h₁,h₂,ht]

theorem table_B6 :
    IsGreatest {x | ∃ M : Masses, Feasible M ∧ X M = x} (48/5:ℝ) :=
  ⟨⟨witness,feasible,by norm_num [X,witness]⟩,
    by rintro _ ⟨M,hm,rfl⟩;exact upper hm⟩

def charge (B : ℝ) (M : Masses) := 2*(B-1)*weight M-B*15*(X M-1)

theorem equation_B9 {M : Masses} (hm : Feasible M) (B : ℝ) :
    charge B M = 15*(B-X M) := by
  unfold charge
  linear_combination (B-1)*hm.balance

theorem conditional_row :
    Feasible witness ∧ X witness = 48/5 ∧ weight witness = 72 ∧ charge 16 witness = 96 ∧
      (1:ℝ)+70000/9980 < 9 ∧ 9 < X witness :=
  ⟨feasible,by norm_num [X,witness,weight,charge]⟩

end
end Leech24.Shortened.Example
