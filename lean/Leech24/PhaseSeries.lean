import Leech24.PhaseCutoff
import Leech24.PhaseExp

/-!
# Certified disks for the individual one-dimensional series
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

def seriesBall (a : ℕ → Ball) : ℕ → Ball
  | 0 => Ball.zero
  | k+1 => (seriesBall a k).add (a k)

theorem seriesBall_ok (a : ℕ → Ball) (f : ℕ → ℂ) (k : ℕ)
    (h : ∀ i < k, (a i).Has (f i)) : (seriesBall a k).Has (∑ i ∈ range k, f i) := by
  induction k with
  | zero => simpa only [seriesBall,range_zero,sum_empty] using Ball.zero_ok
  | succ k ih =>
    rw [seriesBall,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h k (by omega))

def validSeries (t : Test) (j l : ℕ) (n : ℤ) :=
  let arg := argNum t j l n
  decide (7 ≤ l ∧ -12 ≤ n ∧ n ≤ 12) &&
    (List.range 5).all (fun i => decide ((arg i).size ≤ 128*4608)) &&
    (List.range 4).all (fun i => decide ((arg (-(i+1:ℤ))).size ≤ 128*4608))

def oneBall (t : Test) (j l : ℕ) (n : ℤ) :=
  let f := fun m => termBall (argNum t j l n m)
  let s := (seriesBall (fun i => f i) 5).add (seriesBall (fun i : ℕ => f (-(i+1:ℤ))) 4)
  s.enlarge (4*10^48)

theorem oneBall_ok {t : Test} {j l : ℕ} {n : ℤ}
    (h : validSeries t j l n = true) :
    (oneBall t j l n).Has (oneSum t j l n) := by
  simp only [validSeries,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨hl,hn⟩,hp⟩,hm⟩ := h
  have hb := (cutoff t j hl hn).2
  have hd : (Enclose.scale:ℝ) * ‖oneSum t j l n - finiteSum (scalar t j l n)‖ ≤
      (((4*10^48):ℤ):ℝ) := (mul_le_mul_of_nonneg_left hb real_scale.le).trans
    (by norm_num [Enclose.scale])
  unfold oneBall
  apply Ball.Has.enlarge _ hd
  unfold finiteSum
  exact (seriesBall_ok _ _ _ (fun i hi => termBall_ok t j l n i (hp i hi))).add
    (seriesBall_ok _ _ _ (fun i hi => termBall_ok t j l n (-(i+1:ℤ)) (hm i hi)))

def contains (a b : Ball) :=
  decide (|b.center.x-a.center.x|+|b.center.y-a.center.y|+b.err ≤ a.err)

theorem contains_ok {a b : Ball} {u : ℂ}
    (h : contains a b = true) (hb : b.Has u) : a.Has u := by
  rw [contains,decide_eq_true_eq] at h
  apply (norm_sub_le_norm_sub_add_norm_sub ((Enclose.scale:ℂ)*u) b.center.val a.center.val).trans
  apply (add_le_add hb (Complex.norm_le_abs_re_add_abs_im _)).trans
  simp only [Complex.sub_re,Complex.sub_im,Enclose.Z.re,Enclose.Z.im]
  rw [add_comm]
  exact_mod_cast h

end
end Leech24.PhaseTest
