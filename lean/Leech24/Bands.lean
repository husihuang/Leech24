import Leech24.TransferTest
import Leech24.WindowGlobal
import Leech24.Equation8

/-!
# Radial coordinates and affine functions on a band
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

def axis (s : Bool) (d : ℝ) := if s then 8-d else 8+d
def height (s : Bool) : ℝ := if s then 1 else 0

def cut (i : ℕ) (d : ℝ) := min 1 (max 0 ((i:ℝ)-10*d))

theorem dist_axis (hd : 0 ≤ d) (s : Bool) : |axis s d - 8| = d := by
  cases s <;> simp [axis,abs_of_nonneg hd]

structure InBand (g a b : ℚ) (d : ℝ) : Prop where
  lo : a ≤ d
  hi : d ≤ b
  edge : d < b ∨ 5*(g:ℝ) < d

def clean (a b k : ℚ) := decide (b ≤ k) || decide (k ≤ a)

theorem InBand.branch (h : InBand g a b d) {k : ℚ} (hk : k ≤ 5*g)
    (hc : clean a b k = true) : d < (k:ℝ) ↔ a < k := by
  refine ⟨fun hd => by exact_mod_cast h.lo.trans_lt hd,fun ha => ?_⟩
  rw [clean,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hc
  rcases h.edge with he|he
  · exact he.trans_le (by exact_mod_cast hc.resolve_right (not_le.mpr ha))
  have ht : (k:ℝ) ≤ 5*(g:ℝ) := by exact_mod_cast hk
  have hu : (b:ℝ) ≤ k := by exact_mod_cast hc.resolve_right (not_le.mpr ha)
  linarith [h.hi]

structure Aff where
  c : ℚ
  m : ℚ

namespace Aff

def val (p : Aff) (d : ℝ) := (p.c:ℝ)+p.m*d
def add (p q : Aff) : Aff := ⟨p.c+q.c,p.m+q.m⟩
def mul (u : ℚ) (p : Aff) : Aff := ⟨u*p.c,u*p.m⟩

@[simp] theorem val_add (p q : Aff) (d : ℝ) :
    (p.add q).val d = p.val d + q.val d := by simp [add,val]; ring

@[simp] theorem val_mul (u : ℚ) (p : Aff) (d : ℝ) :
    (p.mul u).val d = (u:ℝ)*p.val d := by simp [mul,val]; ring

@[simp] theorem val_zero (d : ℝ) : (⟨0,0⟩ : Aff).val d = 0 := by simp [val]

end Aff
end
end Leech24.Radial
