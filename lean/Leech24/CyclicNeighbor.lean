import Leech24.PrimitiveCharacter

/-!
# The common sublattice and the two cyclic extensions
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} {n : ℕ} {c x y z : Space} {k j : ℤ}

def common (L : Submodule ℤ Space) (c : Space) : Submodule ℤ Space :=
  AddSubgroup.toIntSubmodule {
    carrier := {x | x ∈ L ∧ integral ⟪c,x⟫}
    zero_mem' := ⟨L.zero_mem,0,by simp⟩
    add_mem' := by
      rintro x y ⟨hx,h₁⟩ ⟨hy,h₂⟩
      exact ⟨L.add_mem hx hy,by rw [inner_add_right]; exact h₁.add h₂⟩
    neg_mem' := by
      rintro x ⟨hx,k,hk⟩
      exact ⟨L.neg_mem hx,-k,by rw [inner_neg_right,hk,Int.cast_neg]⟩ }

theorem common_mem : x ∈ common L c ↔ x ∈ L ∧ integral ⟪c,x⟫ := Iff.rfl

theorem common_le (L : Submodule ℤ Space) (c : Space) : common L c ≤ L :=
  fun _ hx => (common_mem.mp hx).1

def neighbor (L : Submodule ℤ Space) (c : Space) : Submodule ℤ Space :=
  AddSubgroup.toIntSubmodule {
    carrier := {x | ∃ k : ℤ, x - k • c ∈ common L c}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro x y ⟨j,hj⟩ ⟨k,hk⟩
      exact ⟨j+k,by rw [add_smul,add_sub_add_comm]; exact (common L c).add_mem hj hk⟩
    neg_mem' := by
      rintro x ⟨k,hk⟩
      exact ⟨-k,by rw [neg_smul,neg_sub_neg,← neg_sub]; exact (common L c).neg_mem hk⟩ }

theorem neighbor_mem : x ∈ neighbor L c ↔ ∃ k : ℤ, x - k • c ∈ common L c := Iff.rfl

theorem common_neighbor (L : Submodule ℤ Space) (c : Space) : common L c ≤ neighbor L c :=
  fun _ hx => neighbor_mem.mpr ⟨0,by simpa⟩

theorem generator (L : Submodule ℤ Space) (c : Space) : c ∈ neighbor L c :=
  neighbor_mem.mpr ⟨1,by simp⟩

theorem cyclic_index (M N : Submodule ℤ Space) (u : Space) (hn : 0 < n)
    (hu : u ∈ N) (hfull : ∀ x ∈ N, ∃ k : ℤ, x - k • u ∈ M)
    (hper : ∀ k : ℤ, k • u ∈ M ↔ (n:ℤ) ∣ k) :
    M.toAddSubgroup.relIndex N.toAddSubgroup = n := by
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  let f (i : Fin n) := (i.val:ℤ) • u
  suffices M.toAddSubgroup.relIndex N.toAddSubgroup = Nat.card (Fin n) by simpa
  refine relIndex_of_reps _ _ f (fun i => N.smul_mem _ hu) ?_ ?_
  · intro x hx
    obtain ⟨k,hk⟩ := hfull _ hx
    have hl := Int.emod_nonneg k hn'.ne'
    have ht := Int.emod_lt_of_pos k hn'
    let i : Fin n := ⟨(k % (n:ℤ)).toNat,by omega⟩
    have hi : (i.val:ℤ) = k % (n:ℤ) := Int.toNat_of_nonneg hl
    have hm : (k - (i.val:ℤ)) • u ∈ M := by
      rw [hper,hi,Int.emod_def,sub_sub_cancel]
      exact dvd_mul_right _ _
    rw [sub_smul] at hm
    exact ⟨i,by simpa only [sub_add_sub_cancel] using M.add_mem hk hm⟩
  intro i j hij
  unfold f at hij
  rw [← sub_smul,hper,← Int.modEq_iff_dvd] at hij
  have hi : (i.val:ℤ) % n = i.val := Int.emod_eq_of_lt (by omega) (by omega)
  have hj : (j.val:ℤ) % n = j.val := Int.emod_eq_of_lt (by omega) (by omega)
  unfold Int.ModEq at hij
  omega

theorem Primitive.neighbor_index (e : Primitive L c n) :
    (common L c).toAddSubgroup.relIndex (neighbor L c).toAddSubgroup = n := by
  apply cyclic_index _ _ c e.pos (generator _ _) (fun _ hx => neighbor_mem.mp hx)
  intro k
  rw [common_mem,e.mem_iff]
  refine ⟨And.left,fun hk => ⟨hk,2*k,?_⟩⟩
  rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,real_inner_self_eq_norm_sq,
    ← q,e.norm]
  push_cast; ring

end
end Leech24.Cover
