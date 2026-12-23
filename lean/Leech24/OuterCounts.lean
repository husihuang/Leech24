import Leech24.MergeCounts

/-!
# From absolute site counts to the relative outer shells
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

variable [NeZero n] [NeZero r]

omit [NeZero r] in
theorem relative_points (W : Witness r n) (hk : 0 < k) :
    Set.BijOn (fun y => y-W.hole.center) (sphere n W.centerNum k)
      {x | Level W.hole x k} := by
  have hq : 2 < sqRadius n k := by
    rw [sqRadius]; have := len_pos n; exact lt_add_of_pos_right _ (by positivity)
  refine ⟨?_,fun _ _ _ _ he => sub_left_inj.mp he,?_⟩
  · rintro y ⟨hy,he⟩
    change q (y-W.hole.center) = _ at he
    refine ⟨⟨by rw [add_sub_cancel]; exact hy,fun a i h => ?_⟩,he⟩
    change y-W.hole.center = _ at h
    rw [h,W.hole.radius] at he
    exact hq.ne he
  intro x hx
  refine ⟨W.hole.center+x,⟨hx.1.1,?_⟩,add_sub_cancel_left _ _⟩
  change q (W.hole.center + x - W.hole.center) = _
  rw [add_sub_cancel_left]
  exact hx.2

def rowOf (W : Witness r n) (i : Fin 8) : ℕ := (sphere n W.centerNum i.val).ncard

omit [NeZero r] in
theorem row_outer (W : Witness r n) (i : Fin 8) (hi : 0 < i.val) :
    {x | Level W.hole x i.val}.ncard = rowOf W i := by
  have h := relative_points W hi
  rw [← h.image_eq,Set.ncard_image_of_injOn h.injOn]
  rfl

omit [NeZero r] in
theorem row_eq {W : Witness r n} {z : ℕ} (h : Valid n W.centerNum 0 4096 z)
    (hn : 7 ≤ n) (f : Fin 8 → ℕ) (he : ∀ i : Fin 8, extract n i.val z = f i) :
    rowOf W = f := by
  funext i
  exact (read_block h hn (Nat.le_of_lt_succ i.isLt)).trans (he i)

open Matrix
open scoped Matrix
def counts7 : Fin 8 → ℕ := ![28,49,196,686,1960,5145,12348,27454]
def counts9 : Fin 8 → ℕ := ![27,27,81,243,594,1377,2916,5967]
def counts25 : Fin 8 → ℕ := ![25,5,5,10,15,25,35,55]

def Table : Prop :=
  rowOf hole7 = counts7 ∧ rowOf hole9 = counts9 ∧ rowOf hole25 = counts25

theorem table_of_counts
    (h₁ : Valid 7 Data7.centerNum 0 4096 (encode 7 28 49 196 686 1960 5145 12348 27454))
    (h₂ : Valid 9 Data9.centerNum 0 4096 (encode 9 27 27 81 243 594 1377 2916 5967))
    (h₃ : Valid 25 Data25.centerNum 0 4096 (encode 25 25 5 5 10 15 25 35 55)) : Table :=
  ⟨row_eq (W := hole7) h₁ (by decide) counts7 (by decide +kernel),
   row_eq (W := hole9) h₂ (by decide) counts9 (by decide +kernel),
   row_eq (W := hole25) h₃ (by decide) counts25 (by decide +kernel)⟩

end
end Leech24.Counting
