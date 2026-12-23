import Leech24.MaskSum

/-!
# From row certificates to the strict primal inequalities on a cycle
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

variable {v : Turn n} {u : Fin n → ℤ}

variable {M : Mask n} {F : Form} {z : Fin n → ℤ} {s : Bool} {X : Atlas n}

def linked (F : Form) : List (Fin n → ℤ) → List (Mask n) → Bool
  | [], [] => true
  | z::zs, M::Ms => decide (M.Valid F z false) && linked F zs Ms
  | _, _ => false

theorem linked_rows {G : List (Fin n → ℤ)} {Ms : List (Mask n)}
    (h : linked F G Ms = true) : ∀ z ∈ G, ∃ M : Mask n, M.Valid F z false := by
  induction G generalizing Ms with
  | nil => simp
  | cons z zs ih =>
    cases Ms with
    | nil => simp [linked] at h
    | cons M Ms =>
      simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hh
      · exact ⟨M,h.1⟩
      exact ih h.2 y hh

structure Checked (X : Atlas n) (F : Form) : Prop where
  level : 0 < F.level
  bad : ∃ M : Mask n, M.Valid F (fun _ => 0) true
  good : ∀ z ∈ X.rays, ∃ M : Mask n, M.Valid F z false

theorem Checked.large (h : Checked X F) (hl : ∀ i, -4.6 ≤ d i) (hz : mean d ≤ 0) :
    F.level < F.score d := by
  obtain ⟨M,hm⟩ := h.bad
  exact hm.bad hl hz

theorem Checked.solution (h : Checked X F) (hl : ∀ i, -4.6 ≤ d i) (hz : 0 < mean d) :
    StrictSolution d (F.score d) := by
  apply X.solve
  · rw [← mean_total]; exact mul_pos (len_pos n) hz
  intro z hm v
  obtain ⟨M,he⟩ := h.good z hm
  rw [← F.invariant d v]
  exact he.good (fun i => hl (turn v i))

theorem Checked.positive (h : Checked X F) (hl : ∀ i, -4.6 ≤ d i) : 0 < F.score d := by
  rcases le_or_gt (mean d) 0 with he|he
  · exact h.level.trans (h.large hl he)
  obtain ⟨w,hw,_,hs⟩ := h.solution hl he
  exact pos_of_mul_pos_right ((sum_nonneg fun i _ => hw i).trans_lt hs) (len_pos n).le

theorem Checked.usable (h : Checked X F) (hl : ∀ i, -4.6 ≤ d i) (he : F.score d ≤ F.level) :
    StrictSolution d (F.score d) :=
  h.solution hl (lt_of_not_ge (fun hu => he.not_gt (h.large hl hu)))

end
end Leech24.Cycles
