import Leech24.GolayUniqueness
import Leech24.AxisDual

/-!
# Isometric identification with the fixed polynomial model
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C D : BCode} {O T : Finset Ax} {i j : Ax}

open Real
def renameAxes (e : Equiv.Perm Ax) (x : Space) : Space := WithLp.toLp 2 (fun i => x (e.symm i))

@[simp] theorem rename_at (e : Equiv.Perm Ax) (x : Space) (i : Ax) :
    renameAxes e x i = x (e.symm i) := rfl

theorem rename_q (e : Equiv.Perm Ax) (x : Space) : q (renameAxes e x) = q x := by
  rw [q_coord,q_coord]
  exact e.symm.sum_comp (fun i => x i^2)

def axesIso (e : Equiv.Perm Ax) : Space ≃ₗᵢ[ℝ] Space where
  toFun := renameAxes e
  invFun := renameAxes e.symm
  left_inv x := by ext i; exact congrArg (fun j => x j) (e.symm_apply_apply i)
  right_inv x := by ext i; exact congrArg (fun j => x j) (e.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖renameAxes e x‖ = ‖x‖
    have he := rename_q e x
    unfold q at he
    nlinarith [norm_nonneg x,norm_nonneg (renameAxes e x)]

@[simp] theorem axes_at (e : Equiv.Perm Ax) (x : Space) (i : Ax) :
    axesIso e x i = x (e.symm i) := rfl

theorem axes_basis (e : Equiv.Perm Ax) (i : Ax) :
    axesIso e (basisVec i) = basisVec (e i) := by
  ext j; simp only [axes_at,basis_at,e.symm_apply_eq]

theorem move_point (e : Equiv.Perm Ax) (b : ℤ) (c : Word) (z : ZVec) :
    axesIso e (leechPoint b c z) = leechPoint b (relabel e c) (z ∘ e.symm) := by
  ext i
  simp only [axes_at,leechPoint,PiLp.smul_apply,iv_at,leechNum_at,bits,relabel,Function.comp_apply]

theorem CodeIso.leech {e : Equiv.Perm Ax} (h : CodeIso C D e) {x : Space}
    (hx : x ∈ Leech C) : axesIso e x ∈ Leech D := by
  obtain ⟨c,b,z,hc,hb,hz,rfl⟩ := hx
  refine ⟨_,_,_,(h _).mp hc,hb,?_,move_point e b c z⟩
  rw [tot_eq,show ∑ i, (z ∘ e.symm) i = tot z from e.symm.sum_comp z]
  exact hz

theorem CodeIso.leech_iff {e : Equiv.Perm Ax} (h : CodeIso C D e) (x : Space) :
    x ∈ Leech C ↔ axesIso e x ∈ Leech D := by
  refine ⟨h.leech,fun hx => ?_⟩
  have he : axesIso e.symm (axesIso e x) = x := by
    ext i
    exact congrArg (fun j => x j) (e.symm_apply_apply i)
  exact he ▸ h.symm.leech hx

theorem standard_iso (hC : Golay C) :
    ∃ e : Equiv.Perm Ax, ∀ x, x ∈ Leech C ↔ axesIso e x ∈ Standard.Λ := by
  obtain ⟨e,he⟩ := golay_uniqueness hC Standard.polynomial_golay
  refine ⟨e,fun x => ?_⟩
  change _ ↔ axesIso e x ∈ (Standard.Λ : Set Space)
  rw [Standard.standard_set,he.leech_iff]

theorem identify_grid {N : Submodule ℤ Space} (h : GoodCode N)
    (ha : ∃ a, ∀ x, x ∈ N ↔ √2 • signIso a x ∈ Leech (code N)) :
    ∃ U : Space ≃ₗᵢ[ℝ] Space, ∀ x, x ∈ N ↔ √2 • U x ∈ Standard.Λ := by
  obtain ⟨e,he⟩ := standard_iso h.golay
  obtain ⟨a,ha⟩ := ha
  refine ⟨(signIso a).trans (axesIso e),fun x => ?_⟩
  rw [ha,he,map_smul]
  rfl

end
end Leech24.Frame
