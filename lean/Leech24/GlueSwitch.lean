import Leech24.GlueMinima
import Leech24.GlueLines

/-!
# From integer sign tests to distinct lines and switches on the half-lattice
-/
namespace Leech24.SwitchTest
noncomputable section
open Module
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}
variable {x x' : Ambient} {g h t : GroupNo} {i j : LineNo}

def line (g : GroupNo) (i : LineNo) := embed (point g i)

def short (g : GroupNo) := embed (negative g)

theorem half (e : Bool) (g : GroupNo) (i : LineNo) :
    (2:ℝ) • line g i ∈ M e ∧ line g i ∉ M e := by
  have hh := embed_mem.mpr (point_check e g i).1
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ] at hh
  norm_num at hh
  exact ⟨hh,mt embed_mem.mp (point_check e g i).2.1⟩

theorem cosets (e : Bool) (g h : GroupNo) (i j : LineNo) :
    line g i - line h j ∈ M e ↔ g = h := by
  rw [line,line,← map_sub,embed_mem]
  exact class_check e g h i j

theorem distinct (g : GroupNo) (hn : i ≠ j) :
    line g i ≠ line g j ∧ line g i ≠ -line g j := by
  have ht := dot_check g i j
  rw [if_neg hn] at ht
  have hs := dot_check g j j
  rw [if_pos rfl] at hs
  constructor
  · intro he
    have hh : raw g i = raw g j := congrArg Prod.fst (embed_inj he)
    unfold dot at ht hs
    rw [hh] at ht
    omega
  intro he
  rw [line,line,← map_neg] at he
  have hh : raw g i = -raw g j := congrArg Prod.fst (embed_inj he)
  unfold dot at ht hs
  simp only [hh,Pi.neg_apply,neg_mul,sum_neg_distrib] at ht
  omega

theorem switch_int (hne : g ≠ h) (i : LineNo) :
    (∑ j, sign g h i j • point g j) = (2:ℤ) • point h i := by
  ext k <;> simp [point,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,switch_check g h hne]

theorem half_sum (hne : g ≠ h) (i : LineNo) :
    line h i = (1/2:ℝ) • ∑ j, (sign g h i j:ℝ) • line g j := by
  have he := congrArg embed (switch_int hne i)
  simp only [map_sum,map_zsmul,← Int.cast_smul_eq_zsmul ℝ] at he
  unfold line
  rw [he,smul_smul]
  norm_num

theorem table_H2 (e : Bool) (g : GroupNo) (i : LineNo) :
    100 * (form e (line g i)-1) = (coefficient e g i:ℝ) := by
  have hm := deformed_val e (point g i)
  rw [(point_check e g i).2.2] at hm
  push_cast at hm
  unfold line
  linarith

theorem short_coset (hu : uniform e g) :
    100 * (1-form e (short g)) = (depth e:ℝ) ∧
    ∀ i, line g i-short g ∈ M e := by
  obtain ⟨ha,hb⟩ := negative_check e g hu
  refine ⟨?_,fun i => ?_⟩
  · have hm := deformed_val e (negative g)
    rw [ha] at hm
    push_cast at hm
    unfold short
    linarith
  rw [line,short,← map_sub,embed_mem]
  exact hb i

end
end Leech24.SwitchTest
