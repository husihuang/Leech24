import Leech24.LeechIdentification
import Leech24.FirstShell

/-!
# Finiteness of the full orthogonal stabilizer of the standard Leech lattice
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

abbrev Rot := Space ≃ₗᵢ[ℝ] Space

def group24 : Subgroup Rot where
  carrier := {g | ∀ x, x ∈ Standard.Λ ↔ g x ∈ Standard.Λ}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {a b} ha hb x => (hb x).trans (ha (b x))
  inv_mem' := by
    intro g hg x
    change x ∈ Standard.Λ ↔ g.symm x ∈ Standard.Λ
    exact ((hg _).trans (by rw [LinearIsometryEquiv.apply_symm_apply])).symm

abbrev Aut := ↥group24

theorem act_mem (g : Aut) (x : Space) : x ∈ Standard.Λ ↔ g.val x ∈ Standard.Λ :=
  g.property x

theorem iso_q (u : Rot) (x : Space) : q (u x) = q x := by simp [q]

theorem double_axis (i : Ax) :
    (sqrt 2 * 2) • basisVec i ∈ Frame.Shell.sphere star_golay 8 := by
  rw [Frame.Shell.mem_sphere]
  constructor
  · rw [mul_smul]
    refine ⟨(2:ℝ) • basisVec i,?_,rfl⟩
    change _ ∈ Model starCode
    refine Or.inl ⟨0,starCode.zero_mem,unitZ i+unitZ i,by rw [map_add,tot_unitZ]; decide,?_⟩
    simp [two_smul,basisVec]
  · rw [q_smul,mul_pow,Real.sq_sqrt (by norm_num),basis_norm]
    norm_num

def axisImages (g : Aut) (i : Ax) : ↥(Frame.Shell.sphere star_golay 8) :=
  ⟨g.val ((sqrt 2 * 2) • basisVec i),by
    obtain ⟨hm,hq⟩ := Frame.Shell.mem_sphere.mp (double_axis i)
    exact Frame.Shell.mem_sphere.mpr ⟨(act_mem g _).mp hm,(iso_q _ _).trans hq⟩⟩

theorem axis_injective : Function.Injective axisImages := by
  intro g h he
  have eq (i : Ax) : g.val (basisVec i) = h.val (basisVec i) := by
    have hx := congrArg Subtype.val (congrFun he i)
    change g.val ((sqrt 2 * 2) • basisVec i) = h.val ((sqrt 2 * 2) • basisVec i) at hx
    rw [map_smul,map_smul] at hx
    exact smul_right_injective Space (by positivity : sqrt 2 * 2 ≠ 0) hx
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro x
  rw [← basis_sum x,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,eq]

instance finite_aut : Finite Aut := Finite.of_injective _ axis_injective
instance fintype_aut : Fintype Aut := Fintype.ofFinite _

theorem aut_of_code {e : Equiv.Perm Ax} (h : CodeIso polynomialCode polynomialCode e) :
    axesIso e ∈ group24 := by
  intro x
  change x ∈ (Standard.Λ : Set Space) ↔ axesIso e x ∈ (Standard.Λ : Set Space)
  rw [standard_set,h.leech_iff]

end
end Leech24.Symmetry
