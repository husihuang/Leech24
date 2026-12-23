import Leech24.SupportAtlas

/-!
# Every nonconstant dual obstruction admits a certified elimination
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

variable {z t : Fin n → ℤ} {V : Ray n} {v : Turn n} {m : ℕ}

structure Reads (V : Ray n) (m : ℕ) : Prop where
  lt : m < 2^(2*n)
  p : ∀ i : Fin n, (col (2*n) i.val).testBit m = true ↔ 0 < V.p i
  u : ∀ i : Fin n, (col (2*n) (n+i.val)).testBit m = true ↔ 0 < V.u i

theorem Reads.good (h : Reads V m) (he : (goodRow z v).testBit m = true) :
    (codeRay (z ∘ turn v)).active ⊆ V.active := by
  have hh := block_ok h.lt he
  rintro ⟨_|_,i⟩ hi <;> rw [Ray.mem_active] at hi ⊢
  · apply (h.p i).mp
    exact (hh i).1 ((Int.cast_pos (R := ℝ)).mp hi)
  apply (h.u i).mp
  apply (hh i).2
  rw [← Int.cast_pos (R := ℝ),row_level]
  exact hi

theorem Reads.bad (h : Reads V m) (hv : V.Feasible) (ha : 0 < V.a)
    (ht : 0 < ∑ i, t i) (he : (badRow t v).testBit m = true) : False := by
  have hh := block_ok h.lt he
  apply V.exclusion hv ha (fun i => (t (turn v i):ℝ))
  · rw [turn_sum v (fun i => (t i:ℝ))]
    exact_mod_cast ht
  · intro i hi hp
    rw [← cast_turn] at hi
    have hl : 0 < -lapZ t (turn v i) := neg_pos.mpr (by exact_mod_cast hi)
    have ha' := (hh i).1 hl
    rw [(h.p i).mpr hp] at ha'
    contradiction
  intro i hi hu
  have ha' := (hh i).2 (Int.cast_pos.mp hi)
  rw [(h.u i).mpr hu] at ha'
  contradiction

theorem Atlas.contains (X : Atlas n) (hv : V.Feasible) (ha : 0 < V.a) :
    ∃ z ∈ X.rays, ∃ v, (codeRay (z ∘ turn v)).active ⊆ V.active := by
  obtain ⟨j,hj,hp,hu⟩ := pair_row V.p V.u
  have h : Reads V j := ⟨hj,hp,hu⟩
  have he := congrArg (fun x : ℕ => x.testBit j) X.covers
  change (allBits _ _).testBit j = (full _).testBit j at he
  rw [full_ok,decide_eq_true hj,allBits,Nat.testBit_or,Bool.or_eq_true] at he
  rcases he with he|he
  · obtain ⟨z,hz,v,hv⟩ := read_orbit he
    exact ⟨z,hz,v,h.good hv⟩
  obtain ⟨t,ht,v,ht'⟩ := read_orbit he
  exact (h.bad hv ha (X.pos _ ht) ht').elim

theorem Atlas.solve (X : Atlas n) (hd : 0 < ∑ i, d i)
    (h : ∀ z ∈ X.rays, ∀ v : Turn n, 0 < (codeRay z).price (d ∘ turn v) B) :
    StrictSolution d B := by
  apply Ray.primal hd
  intro V hv ha
  obtain ⟨z,hz,v,hs⟩ := X.contains hv ha
  refine ⟨_,(X.valid _ hz).feasible v,by norm_num [codeRay],hs,?_⟩
  have hh := h z hz (undo v)
  unfold Ray.price codeRay at hh ⊢
  simp only [Function.comp_apply] at hh ⊢
  rw [turn_product v (fun i => (z i:ℝ)) d]
  exact hh

end
end Leech24.Cycles
