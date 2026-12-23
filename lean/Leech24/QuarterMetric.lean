import Leech24.QuarterVectors

/-!
# The nearest-integer obstruction, its norm consequence and self-orthogonality
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {d : Word} {z : ZVec}

theorem q_coord (x : Space) : q x = ∑ i, x i^2 := by
  change ‖x‖^2 = _
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  simp [dotProduct,sq]

theorem quarter_norm (d : Word) : q (quarter d) = 1.5 := by
  have hh i : quarter d i^2 = 1/16 := by
    rw [quarter_at]
    rcases bits_cases d i with h|h <;> norm_num [h]
  rw [q_coord,Finset.sum_congr rfl (fun i _ => hh i)]
  norm_num [Ax]

theorem quarter_gain (d : Word) (z : ZVec) (i : Ax) :
    (if z i = 0 then (0:ℝ) else 1/2) ≤ (quarter d i + iv z i)^2 - (quarter d i)^2 := by
  rw [quarter_at,iv_at]
  split
  next hz => simp [hz]
  next hz =>
    have ht : (z i:ℝ) ≤ -1 ∨ 1 ≤ (z i:ℝ) := by
      exact_mod_cast (show z i ≤ -1 ∨ 1 ≤ z i by omega)
    rcases bits_cases d i with h|h <;> rw [h] <;> push_cast <;>
      rcases ht with h'|h' <;> nlinarith

theorem quarter_nonzero (d : Word) (hz : z ≠ 0) : 2 ≤ q (quarter d + iv z) := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have he := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => if z j = 0 then (0:ℝ) else 1/2)
    (fun _ _ => by dsimp only; split <;> norm_num) (Finset.mem_univ i)
  simp only [if_neg hi] at he
  have hs := he.trans (Finset.sum_le_sum fun j _ => quarter_gain d z j)
  rw [Finset.sum_sub_distrib,← q_coord (quarter d),quarter_norm] at hs
  rw [q_coord]
  simp only [PiLp.add_apply]
  linarith

theorem NoNearest.four_min (h : NoNearest N) (h₄ : Doubles N)
    (x : Space) (hx : x ∈ N) (ho : Four x) : 2 ≤ q x := by
  obtain ⟨d,z,rfl⟩ := h₄.nearest hx ho
  apply quarter_nonzero
  intro he
  exact h d (by simpa [he] using hx)

theorem meet_add (d c f : Word) :
    meet d (c+f) + 2*dot (bits d) (carry c f) = meet d c + meet d f := by
  have hh := congrArg (dot (bits d)) (bits_add c f)
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib] at hh
  unfold meet dot
  linarith

theorem NoNearest.offset (h : NoNearest N) (hN : ExactGrid N) (hx : quarter d + iv z ∈ N)
    (c : code N) : parityE c = (-(meet d c.val : ℤ):ZMod 2) := by
  have he := (hN.offset_mod c (-carry d c.val)).mp
    (by rw [map_neg,← sub_eq_add_neg]; exact h.half_in hN hx c.property)
  rw [map_neg,Int.cast_neg] at he
  exact he.symm

theorem NoNearest.selfOrth (h : NoNearest N) (hN : ExactGrid N) (hx : quarter d + iv z ∈ N) :
    SelfOrth N := by
  intro a ha b hb
  have he := hN.offset_add ⟨a,ha⟩ ⟨b,hb⟩
  rw [h.offset hN hx,h.offset hN hx,h.offset hN hx] at he
  change -(meet d (a+b) : ZMod 2) =
    -(meet d a:ZMod 2) + -(meet d b:ZMod 2) + (meet a b:ZMod 2) at he
  have ht := congrArg (fun m : ℤ => (m:ZMod 2)) (meet_add d a b)
  push_cast at ht
  rw [show (2:ZMod 2) = 0 by decide,zero_mul,add_zero] at ht
  rw [ht,neg_add] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  exact add_left_cancel ((add_zero _).trans he).symm

end
end Leech24.Frame
