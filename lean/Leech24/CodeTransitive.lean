import Leech24.OctadOrbit

/-!
# Ordered five-tuples and the action on six points of any octad
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Standard
open Matrix
open scoped Matrix

variable {C D : BCode} {O T : Finset Ax} {n : ℕ}

theorem mark_normalize (h : Marked C O) (hn : n ≤ 6) (x : Fin n → Ax)
    (hm : ∀ i, x i ∈ O) (hd : Function.Injective x) :
    ∃ e, CodeIso C polynomialCode e ∧ (∀ i, e i ∈ baseOctad ↔ i ∈ O) ∧
      ∀ i : Fin n, e (x i) = homeAt i.val := by
  obtain ⟨e,he,he'⟩ := marked_iso h home_octad
  let y (i : ℕ) := if hi : i < n then e (x ⟨i,hi⟩) else 0
  have hym (i : ℕ) (hi : i < n) : y i ∈ baseOctad := by
    rw [show y i = _ from dif_pos hi]
    exact (he' _).mpr (hm _)
  have hyd (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < i) : y i ≠ y j := by
    dsimp only [y]
    rw [dif_pos hi,dif_pos (hj.trans hi)]
    intro heq
    exact (Nat.ne_of_gt hj) (congrArg Fin.val (hd (e.injective heq)))
  obtain ⟨f,hf,hf'⟩ := move_to_front hn y hym hyd
  refine ⟨e.trans f,he.trans hf.1,fun a => (hf.2 _).trans (he' _),fun i => ?_⟩
  simpa only [y,dif_pos i.isLt] using hf' i.val i.isLt

theorem marked_transitive (h : Marked C O) (g : Marked D T) (hn : n ≤ 6)
    (x y : Fin n → Ax) (hx : ∀ i, x i ∈ O) (hy : ∀ i, y i ∈ T)
    (hxd : Function.Injective x) (hyd : Function.Injective y) :
    ∃ e, CodeIso C D e ∧ (∀ i, e i ∈ T ↔ i ∈ O) ∧ ∀ i, e (x i) = y i := by
  obtain ⟨e,he,he',he''⟩ := mark_normalize h hn x hx hxd
  obtain ⟨f,hf,hf',hf''⟩ := mark_normalize g hn y hy hyd
  refine ⟨e.trans f.symm,he.trans hf.symm,fun a => ?_,fun i => ?_⟩
  · change f.symm (e a) ∈ T ↔ a ∈ O
    rw [← hf',Equiv.apply_symm_apply,he']
  change f.symm (e (x i)) = y i
  rw [he'',← hf'',Equiv.symm_apply_apply]

theorem transitive (h : Golay C) (g : Golay D) (hn : n ≤ 5) (x y : Fin n → Ax)
    (hxd : Function.Injective x) (hyd : Function.Injective y) :
    ∃ e, CodeIso C D e ∧ ∀ i, e (x i) = y i := by
  have hs (x : Fin n → Ax) : (Finset.univ.image x).card ≤ 5 :=
    Finset.card_image_le.trans (by simpa)
  obtain ⟨O,hO,ho⟩ := h.marked_through (hs x)
  obtain ⟨T,hT,ht⟩ := g.marked_through (hs y)
  obtain ⟨e,he,_,hxy⟩ := marked_transitive hO hT (by omega) x y
    (fun i => ho (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (fun i => ht (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hxd hyd
  exact ⟨_,he,hxy⟩

end Standard

end
end Leech24.Frame
