import Leech24.RestrictionLoss

/-!
# A common subspace from the dual inclusion of the radical lattice
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates
variable {D H N L : Submodule ℤ Space} {x u : Space}
variable {X Y G : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G]
variable [DiscreteTopology D] [IsZLattice ℝ D] [DiscreteTopology H] [IsZLattice ℝ H]

omit [DiscreteTopology D] [IsZLattice ℝ D] in
theorem twice_annihilates (he : EvenSq (D : Set Space))
    (h₂ : ∀ x ∈ H, x+x ∈ D) : twice D ≤ recip H := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_twice.mp hx
  apply recip_iff.mpr
  intro u hu
  have hh := he.self_dual_subset hy _ (h₂ u hu)
  rw [inner_add_left,← inner_add_right]
  exact hh

theorem admissible_labels [Finite G] (p : Projection D N G)
    (b : Projection (twice N) N Word)
    (he : EvenSq (D : Set Space)) (h : D ≤ H) (h₂ : ∀ x ∈ H, x+x ∈ D)
    {d ℓ : ℕ} (hd : Nat.card (twoPart G) = 2^d)
    (hℓ : D.toAddSubgroup.relIndex H.toAddSubgroup = 2^ℓ)
    (hj : d+ℓ ≤ 24) :
    ∃ B : BCode, Nat.card B = 2^(24-(d+ℓ)) ∧
      ∀ z ∈ B, ∃ v : N, Dual H v.val ∧ b.π v = z := by
  let c := labels D
  let k := Projection.canonical (recip_le h)
  letI := Projection.finite_quotient (recip_le h)
  let f := includeMap c b p.sub (twice_mono p.sub)
  have hD : D ≤ recip D := fun _ hx => recip_iff.mpr (he.self_dual_subset hx)
  let g := includeMap c k hD (twice_annihilates he h₂)
  have h₀ : Nat.card Word = 2^24 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  have h₁ : Nat.card (Projection.Quot (recip H) (recip D)) = 2^ℓ :=
    k.index.symm.trans ((recip_index h).trans hℓ)
  obtain ⟨B,hB,hA⟩ := enough_labels f g h₀ h₁ ((include_kernel_bound p c b).trans hd.le) hj
  refine ⟨B,hB,fun z hz => ?_⟩
  obtain ⟨a,ha,hz⟩ := hA z hz
  exact ⟨⟨c.rep a,p.sub (c.rep_mem a)⟩,recip_iff.mp
    ((include_ker c k hD (twice_annihilates he h₂) a).mp ha),hz⟩

end
end Leech24.Intermediate
