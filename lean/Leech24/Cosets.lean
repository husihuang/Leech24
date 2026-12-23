import Leech24.SecondSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Assembling the finitely many cosets

The equivalence used here makes both coverage and uniqueness of the
coset representatives explicit.
-/
namespace Leech24
noncomputable section

theorem summable_rows {X Y : Type*} [Fintype X] {f : X × Y → ℂ}
    (h : ∀ x, Summable fun y => f (x, y)) : Summable f := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  exact ⟨fun x => (h x).norm, Summable.of_finite⟩

theorem sum_rows {X Y : Type*} [Fintype X] {f : X × Y → ℂ} {s : X → ℂ}
    (h : ∀ x, HasSum (fun y => f (x, y)) (s x)) :
    HasSum f (∑ x, s x) := by
  have hs : Summable f := summable_rows fun x => (h x).summable
  have he : (∑' xy, f xy) = ∑ x, s x := by
    rw [hs.tsum_prod, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ => (h x).tsum_eq
  exact he ▸ hs.hasSum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {D N : Submodule ℤ V} {G X : Type*} [AddCommGroup G] [AddCommGroup X]
variable {T : TwoLifts D G} {R : Representatives T X}
namespace Representatives

structure Transversal (R : Representatives T X) (N : Submodule ℤ V) : Prop
    extends R.Presents N where
  sub : D ≤ N
  unique : ∀ x y, R.rep x - R.rep y ∈ D → x = y

def Transversal.equiv (p : R.Transversal N) : X × D ≃ N := by
  let f : X × D → N := fun x =>
    ⟨x.2.val + R.rep x.1, N.add_mem (p.sub x.2.property) (p.mem x.1)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨x, u⟩ ⟨y, v⟩ he
    have h : u.val + R.rep x = v.val + R.rep y := congrArg Subtype.val he
    have hxy := p.unique x y (by
      rw [show R.rep x - R.rep y = v.val - u.val from by
        calc
          _ = (u.val + R.rep x) - (u.val + R.rep y) := by abel
          _ = _ := by rw [h]; abel]
      exact D.sub_mem v.property u.property)
    subst y
    exact Prod.ext rfl (Subtype.ext (add_right_cancel h))
  · intro v
    obtain ⟨x, z, hz, he⟩ := p.full v v.property
    exact ⟨(x, ⟨z, hz⟩), Subtype.ext ((add_comm _ _).trans he.symm)⟩

omit [InnerProductSpace ℝ V] in
@[simp] theorem Transversal.equiv_apply (p : R.Transversal N) (x : X) (u : D) :
    (p.equiv (x,u)).val = u.val + R.rep x := rfl

omit [InnerProductSpace ℝ V] in
theorem Transversal.sum [Fintype X] (p : R.Transversal N) {f : V → ℂ} {s : X → ℂ}
    (h : ∀ x, HasSum (fun u : D => f (u.val + R.rep x)) (s x)) :
    HasSum (fun v : N => f v.val) (∑ x, s x) := by
  rw [← p.equiv.hasSum_iff]
  exact sum_rows h

end Representatives
end
end Leech24
