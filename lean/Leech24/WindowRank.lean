import Leech24.TraceRank
import Leech24.Parity
import Mathlib.Tactic.FieldSimp

/-!
# The rational rank estimate of Section 2.1

Use the coefficient c(t) on the actual vector instead of normalizing
the vector and taking a square root. The corresponding trace weight is
b(t) = c(t)·8(1+t). This keeps all pair estimates rational.
-/
namespace Leech24.Window
noncomputable section
open Module
open scoped RealInnerProductSpace

def dev (s : ℝ) := (s - 8) / 8
def b (t : ℝ) := (1+t)^2 / (1+2*t)
def c (t : ℝ) := (1+t) / (8*(1+2*t))
def h (t : ℝ) := 1 - 23*t^2/(1+2*t)

def small (t : ℝ) := -1/4 ≤ t ∧ t ≤ 1/4

theorem range {s : ℝ} (hs : |s-8| ≤ 2) : small (dev s) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hs
  unfold small dev
  constructor <;> linarith

theorem den {s : ℝ} (hs : small s) : 0 < 1+2*s := by linarith [hs.1]

theorem c_pos {s : ℝ} (hs : small s) : 0 < c s :=
  div_pos (by linarith [hs.1]) (mul_pos (by norm_num) (den hs))

theorem b_pos {s : ℝ} (hs : small s) : 0 < b s :=
  div_pos (pow_pos (by linarith [hs.1]) _) (den hs)

theorem diagonal (s : ℝ) (hs : small (dev s)) : c (dev s) * s = b (dev s) := by
  have hp := den hs
  have he : s = 8 * (1+dev s) := by unfold dev; ring
  unfold c b
  conv_lhs => rhs; rw [he]
  field_simp

theorem trace_weight {t : ℝ} (ht : small t) : h t = 24 - 23 * b t := by
  have hd := den ht
  unfold h b
  generalize he : 1 + 2*t = d at *
  field_simp
  rw [← he]
  ring

/-- The exact remainder when clearing both denominators in the article. -/
theorem pair_identity {s t : ℝ} (hs : small s) (ht : small t) :
    b s * b t - (b s + b t) / 2 - c s * c t * (4*(s+t))^2 =
      (s-t)^2 * (1-s-t-s*t) / (4 * (1+2*s) * (1+2*t)) := by
  have hd := den hs
  have he := den ht
  unfold b c
  generalize ha : 1 + 2*t = a at *
  generalize hb : 1 + 2*s = d at *
  field_simp
  rw [← ha, ← hb]
  ring

theorem pair_bound {s t u : ℝ} (hs : small s) (ht : small t) (hu : |u| ≤ 4*(s+t)) :
    c s * c t * u ^ 2 ≤ b s * b t - (b s + b t) / 2 := by
  have hp : 0 ≤ 1-s-t-s*t := by
    have hm := mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 1+t by linarith [ht.1])
    nlinarith [ht.2]
  have hx : u ^ 2 ≤ (4*(s+t))^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  apply (mul_le_mul_of_nonneg_left hx (mul_pos (c_pos hs) (c_pos ht)).le).trans
  rw [← sub_nonneg, pair_identity hs ht]
  exact div_nonneg (mul_nonneg (sq_nonneg _) hp)
    (mul_pos (mul_pos (by norm_num) (den hs)) (den ht)).le

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {v w : V} {S : Set V}

/-- The input from parity is a two-sided estimate. -/
theorem inner_bound (hm : MinSq (L : Set V) 4) (hw : w ∈ L)
    (hc : SameClass L v w) (hne : v ≠ w) (hn : v ≠ -w) :
    |⟪v, w⟫| ≤ 4 * (dev (q v) + dev (q w)) := by
  obtain ⟨hl, hr⟩ := parity_two_sided hm hw hc hne hn
  rw [q_sub] at hl
  rw [q_add] at hr
  unfold dev
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [FiniteDimensional ℝ V]

theorem line_sum (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hS : S ⊆ paritySet L v) (hr : ∀ x ∈ S, |q x - 8| ≤ 2)
    [Fintype (↥(lines S))] :
    ∑ a : lines S, h (dev (q (signRep a))) ≤ 24 := by
  let t : lines S → ℝ := fun a => dev (q (signRep a))
  have ht (a : lines S) : small (t a) := range (hr _ (signRep_mem a))
  have hh (a : lines S) : h (dev (q (signRep a))) = 24 - 23 * b (t a) :=
    trace_weight (ht a)
  simp_rw [hh]
  refine trace_bound_24 hd signRep (fun a => c (t a)) (fun a => b (t a))
    (fun a => b_pos (ht a)) (fun a => diagonal _ (ht a)) ?_
  intro a d ha
  have h1 := hS (signRep_mem a)
  have h2 := hS (signRep_mem d)
  exact pair_bound (ht a) (ht d) (inner_bound hm h2.1 (h1.2.symm.trans h2.2)
    (signRep_distinct ha).1 (signRep_distinct ha).2)

theorem vector_sum (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hS : S ⊆ paritySet L v) (hr : ∀ x ∈ S, |q x - 8| ≤ 2)
    (hn : ∀ x ∈ S, -x ∈ S) [Fintype (↥S)] :
    ∑ x : S, h (dev (q x.val)) ≤ 48 := by
  classical
  have hz (x : V) (hx : x ∈ S) : x ≠ -x := by
    apply ne_neg
    intro he
    have hu := hr _ hx
    rw [he, q_zero] at hu
    norm_num at hu
  letI : Fintype (↥(lines S)) := (lines_finite (Set.toFinite S)).fintype
  rw [← (signedEquiv hn hz).sum_comp, Fintype.sum_prod_type]
  have ha (a : lines S) :
      ∑ y : Bool, h (dev (q ((signedEquiv hn hz) (a,y)).val)) =
        2 * h (dev (q (signRep a))) := by
    change ∑ y : Bool, h (dev (q (signed a y))) = _
    simp [signed, two_mul]
  simp_rw [ha]
  rw [← Finset.mul_sum]
  linarith [line_sum hd hm hS hr]

end
end Leech24.Window
