import Leech24.ModelGroup

/-!
# A minimal vector and a deep hole with all infinitely many shell tests
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real
variable {C : Submodule (ZMod 2) Word}

theorem basis_norm (i : Ax) : q (basisVec i) = 1 := by
  rw [basisVec,iv_norm,normNum_eq]
  simp [unitZ,Pi.single_apply,ite_pow]

theorem basis_orth {i j : Ax} (h : i ≠ j) : ⟪basisVec i,basisVec j⟫ = 0 := by
  rw [basisVec,basisVec,iv_inner]
  simp [dot,unitZ,Pi.single_apply,Ne.symm h]

def rootVec := √2 • (basisVec 0 + basisVec 1)

theorem root_mem (C : Submodule (ZMod 2) Word) : rootVec ∈ Leech C := by
  apply (model_iff C _).mp
  refine Or.inl ⟨0,C.zero_mem,unitZ 0 + unitZ 1,?_,?_⟩
  · rw [map_add,tot_unitZ,tot_unitZ]; decide
  · rw [half_zero,zero_add,map_add]; rfl

theorem root_norm : q rootVec = 4 := by
  rw [rootVec,q_smul,Real.sq_sqrt (by norm_num),q_add,basis_norm,basis_norm,
    basis_orth (by decide : (0:Ax) ≠ 1)]
  norm_num

theorem int_nonzero {z : ZVec} (hz : z ≠ 0) : 1 ≤ q (iv z) := by
  have he : iv z ≠ 0 := fun h => hz (iv_injective (h.trans (map_zero iv).symm))
  have hp := q_pos he
  rw [iv_norm] at hp ⊢
  have hi : (0:ℤ) < normNum z := by exact_mod_cast hp
  exact_mod_cast (show (1:ℤ) ≤ normNum z by omega)

theorem Golay.unit_hole (hC : Golay C) (i : Ax) (x : Space) (hx : x ∈ Model C) :
    1 ≤ q (x - basisVec i) := by
  rcases hx with ⟨c,hc,z,hz,rfl⟩ | ⟨c,_,z,_,rfl⟩
  · rw [basisVec,add_sub_assoc,← map_sub]
    by_cases h : c = 0
    · subst c; rw [half_zero,zero_add]
      apply int_nonzero
      intro he
      have hh := congrArg tot he
      rw [map_sub,tot_unitZ,map_zero] at hh
      omega
    · have hh : (8:ℝ) ≤ wt c := by exact_mod_cast hC.dist c hc h
      linarith [norm_rep_lower c (z-unitZ i)]
  · have he : quarter 0 + half c + iv z - basisVec i =
        quarter c + iv (bits c + z - unitZ i) := by
      rw [quarter,quarter,half_zero,map_sub,map_add,← half_double,basisVec]
      abel
    rw [he]
    by_cases h : bits c + z - unitZ i = 0
    · rw [h,map_zero,add_zero,quarter_norm]; norm_num
    · linarith [quarter_nonzero c h]

def axisHole (i : Ax) := √2 • basisVec i

theorem Golay.axis_lower (hC : Golay C) (i : Ax) (x : Space) (hx : x ∈ Leech C) :
    2 ≤ q (axisHole i - x) := by
  rw [← hC.lattice_eq] at hx
  obtain ⟨y,hy,hx⟩ := (show ∃ y, y ∈ Model C ∧ √2 • y = x from hx)
  rw [← hx,axisHole,q_sub_comm,← smul_sub,q_smul,Real.sq_sqrt (by norm_num)]
  linarith [hC.unit_hole i y hy]

theorem axis_touch (i : Ax) : q (axisHole i - 0) = 2 := by
  rw [axisHole,sub_zero,q_smul,Real.sq_sqrt (by norm_num),basis_norm,mul_one]

end
end Leech24.Frame
