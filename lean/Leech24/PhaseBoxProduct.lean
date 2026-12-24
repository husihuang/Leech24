import Leech24.PhaseBalls
import Leech24.PhaseGenerators

/-!
# Certified finite products and sums over the quotient
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

open Enclose

def diskProduct : (n : ℕ) → (Fin n → Ball) → Ball
  | 0, _ => Ball.seed
  | n+1, f => (f 0).mul (diskProduct n (fun i => f i.succ))

def diskSum : (n : ℕ) → (Fin n → Ball) → Ball
  | 0, _ => Ball.zero
  | n+1, f => (f 0).add (diskSum n (fun i => f i.succ))

theorem diskProduct_ok {n : ℕ} (f : Fin n → Ball) (g : Fin n → ℂ)
    (hf : ∀ i, (f i).Has (g i)) : (diskProduct n f).Has (∏ i, g i) := by
  induction n with
  | zero =>
    rw [diskProduct,Fintype.prod_empty]
    exact Ball.one
  | succ n ih =>
    rw [diskProduct,Fin.prod_univ_succ]
    exact (hf 0).mul (ih _ _ (fun i => hf i.succ))

theorem diskSum_ok {n : ℕ} (f : Fin n → Ball) (g : Fin n → ℂ)
    (hf : ∀ i, (f i).Has (g i)) : (diskSum n f).Has (∑ i, g i) := by
  induction n with
  | zero =>
    rw [diskSum,Fintype.sum_empty]
    exact Ball.zero_ok
  | succ n ih =>
    rw [diskSum,Fin.sum_univ_succ]
    exact (hf 0).add (ih _ _ (fun i => hf i.succ))

def toX (i j : Fin 2) (k : Fin 4) (h : Fin 3) : X := (i,j,k,h)

def addX (f : X → Ball) :=
  diskSum 2 (fun i => diskSum 2 (fun j => diskSum 4 (fun k =>
    diskSum 3 (fun h => f (toX i j k h)))))

theorem addX_ok (f : X → Ball) (g : X → ℂ)
    (hf : ∀ x, (f x).Has (g x)) : (addX f).Has (∑ x, g x) := by
  simp only [Fintype.sum_prod_type]
  change (addX f).Has (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 4,
    ∑ h : Fin 3, g (toX i j k h))
  exact diskSum_ok _ _ fun i => diskSum_ok _ _ fun j =>
    diskSum_ok _ _ fun k => diskSum_ok _ _ fun h => hf _

end
end Leech24.PhaseTest
