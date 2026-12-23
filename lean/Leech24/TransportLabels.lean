import Leech24.CodePreimage

/-!
# Transporting parity and dual vectors through the same change of basis
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates
variable {D H N L : Submodule ℤ Space} {x u : Space}
variable {P : Space ≃L[ℝ] Space}

def T (P : Space ≃L[ℝ] Space) := P.trans Frame.scale
def pull (P : Space ≃L[ℝ] Space) := LinearMap.adjoint (T P).symm.toLinearMap

theorem pull_pair (P : Space ≃L[ℝ] Space) (u v : Space) :
    ⟪pull P u,T P v⟫ = ⟪u,v⟫ := by
  rw [pull,LinearMap.adjoint_inner_left]
  change ⟪u,(T P).symm (T P v)⟫ = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem pull_inj (P : Space ≃L[ℝ] Space) : Function.Injective (pull P) := by
  intro u v h
  apply ext_inner_right ℝ
  intro w
  rw [← pull_pair P u w,h,pull_pair]

theorem twice_iff (h : Represents N P L) :
    T P x ∈ twice L ↔ x ∈ twice N := by
  rw [mem_twice,mem_twice]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,hz,hz'⟩ := h.onto y hy
    refine ⟨z,hz,(T P).injective ?_⟩
    rw [map_add,he,show T P z = y from hz']
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,(h z).mp hz,map_add (T P) z z⟩

def transport (h : Represents N P L) (c : Projection (twice L) L Word) :
    Projection (twice N) N Word where
  sub := twice_le _
  π := {
    toFun x := c.π ⟨T P x.val,(h _).mp x.property⟩
    map_zero' := by
      have he : (⟨T P (0:N).val,(h _).mp (0:N).property⟩ : L) = 0 :=
        Subtype.ext (map_zero (T P))
      rw [he,map_zero]
    map_add' x y := by
      rw [← map_add]
      exact congrArg c.π (Subtype.ext (map_add (T P) x.val y.val)) }
  onto := by
    intro z
    obtain ⟨x,hx,hx'⟩ := h.onto _ (c.rep_mem z)
    refine ⟨⟨x,hx⟩,?_⟩
    exact (congrArg c.π (show (⟨T P x,(h _).mp hx⟩ : L) = c.sectionMap z
      from Subtype.ext hx')).trans (c.project_section z)
  kernel x := (c.kernel ⟨T P x.val,(h _).mp x.property⟩).trans (twice_iff h)

end
end Leech24.Intermediate
