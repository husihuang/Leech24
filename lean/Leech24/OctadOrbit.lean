import Leech24.OctadMoves

/-!
# The marked octad stabilizer is transitive on ordered six-tuples
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Standard
open Matrix
open scoped Matrix

def relin (e : Equiv.Perm Ax) : Word →ₗ[ZMod 2] Word where
  toFun := relabel e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem check_code_perm (e : Equiv.Perm Ax)
    (h : ∀ i, gen (left (relabel e (poly i))) = relabel e (poly i)) :
    CodeIso polynomialCode polynomialCode e := by
  have hh : polynomialCode ≤ polynomialCode.comap (relin e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change relabel e (poly i) ∈ polynomialCode
    rw [polynomial_eq]
    exact ⟨_,h i⟩
  exact iso_of_map polynomial_golay polynomial_golay e (fun _ hx => hh hx)

def move (i j : Fin 8) : Equiv.Perm Ax :=
  (Equiv.ofBijective (trial i j) ⟨fun _ _ => trial_inj i j _ _,
    Finite.surjective_of_injective (fun _ _ => trial_inj i j _ _)⟩).symm

def Stabilizes (e : Equiv.Perm Ax) :=
  CodeIso polynomialCode polynomialCode e ∧ ∀ a, e a ∈ baseOctad ↔ a ∈ baseOctad

theorem stab_id : Stabilizes (Equiv.refl Ax) := ⟨CodeIso.refl _,fun _ => Iff.rfl⟩

theorem Stabilizes.trans {e f : Equiv.Perm Ax} (he : Stabilizes e) (hf : Stabilizes f) :
    Stabilizes (e.trans f) := ⟨he.1.trans hf.1,fun _ => (hf.2 _).trans (he.2 _)⟩

theorem move_stab (i j : Fin 8) (hi : i.val < 6) (hh : i.val < j.val) :
    Stabilizes (move i j) := by
  refine ⟨check_code_perm _ (fun a => funext (trial_test i j hi hh a)),fun k => ?_⟩
  have ht : poly 0 ((move i j).symm (move i j k)) = poly 0 (move i j k) := trial_base _ _ _
  rw [Equiv.symm_apply_apply] at ht
  rw [baseOctad,coord_supp,coord_supp,ht]

theorem move_next (i : Fin 8) (hi : i.val < 6) (a : Ax) (ha : a ∈ baseOctad)
    (hn : ∀ k : Fin 8, k.val < i.val → a ≠ home k) :
    ∃ e, Stabilizes e ∧ e a = home i ∧ ∀ k : Fin 8, k.val < i.val → e (home k) = home k := by
  obtain ⟨j,rfl⟩ := (home_mem a).mp ha
  have hh : i.val ≤ j.val := le_of_not_gt (fun hx => hn j hx rfl)
  rcases eq_or_lt_of_le hh with he|he
  · rw [Fin.ext he]
    exact ⟨_,stab_id,rfl,fun _ _ => rfl⟩
  have ht := trial_fix i j hi hh
  refine ⟨move i j,move_stab i j hi he,?_,?_⟩
  · apply (move i j).apply_eq_iff_eq_symm_apply.mpr
    exact ht.1.symm
  intro k hk
  apply (move i j).apply_eq_iff_eq_symm_apply.mpr
  exact (ht.2 k hk).symm

def homeAt (i : ℕ) : Ax := home ⟨i%8,by omega⟩

theorem homeAt_val (i : Fin 8) : homeAt i.val = home i := by
  simp [homeAt,Nat.mod_eq_of_lt i.isLt]

theorem move_to_front {n : ℕ} (hn : n ≤ 6) (x : ℕ → Ax)
    (hm : ∀ i < n, x i ∈ baseOctad) (hd : ∀ i < n, ∀ j < i, x i ≠ x j) :
    ∃ e, Stabilizes e ∧ ∀ i < n, e (x i) = homeAt i := by
  induction n with
  | zero => exact ⟨_,stab_id,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨e,he,he'⟩ := ih (by omega) (fun i hi => hm i (by omega)) (fun i hi => hd i (by omega))
    let i : Fin 8 := ⟨n,by omega⟩
    have hx (k : Fin 8) (hk : k.val < n) : e (x k.val) = home k :=
      (he' _ hk).trans (homeAt_val k)
    obtain ⟨f,hf,ha,hb⟩ := move_next i hn (e (x n)) ((he.2 _).mpr (hm _ (by omega)))
      (fun k hk heq => hd n (by omega) k.val hk (e.injective (heq.trans (hx k hk).symm)))
    refine ⟨e.trans f,he.trans hf,fun k hk => ?_⟩
    change f (e (x k)) = homeAt k
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hh
    · exact ha.trans (homeAt_val i).symm
    let j : Fin 8 := ⟨k,by omega⟩
    exact (congrArg f (hx j hh)).trans ((hb j hh).trans (homeAt_val j).symm)

end Standard

end
end Leech24.Frame
