import Leech24.CommonLattice

/-!
# Equation (23), the covolume and both inclusions for a single lattice
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {B : BCode} {d ℓ : ℕ}

def E (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] (B : BCode) :=
  precode (labels L) B

instance (B : BCode) : DiscreteTopology (E L B) := by unfold E; infer_instance
instance (B : BCode) : IsZLattice ℝ (E L B) := by unfold E; infer_instance

structure Choice (e : Decomposition L s) (d ℓ : ℕ) (B : BCode) : Prop where
  small : e.Small d ℓ
  card : Nat.card B = 2^(24-(d+ℓ))
  common : Common e B

theorem choose (he : e.Small d ℓ) : ∃ B, Choice e d ℓ B := by
  obtain ⟨B,hB,h⟩ := common_exists he
  exact ⟨B,he,hB,h⟩

namespace Choice

theorem sub (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] (B : BCode) :
    E L B ≤ L := precode_le _ _
theorem contains (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] (B : BCode) :
    twice L ≤ E L B := twice_precode _ _

theorem index (a : Choice e d ℓ B) :
    (E L B).toAddSubgroup.relIndex L.toAddSubgroup = 2^(d+ℓ) :=
  precode_index _ _ (by linarith [a.small.small]) a.card

theorem volume (a : Choice e d ℓ B) :
    ZLattice.covolume (E L B) = 2^(d+ℓ)*ZLattice.covolume L :=
  precode_vol _ _ (by linarith [a.small.small]) a.card

theorem equation23 (a : Choice e d ℓ B) (hm : MinSq (L : Set Space) 4)
    (hc : CoversSq (L : Set Space) 2) :
    HasSum (fun v : E L B => weight (q v.val)) (2*((2:ℝ)^(24-(d+ℓ))-1)) :=
  equation1 (by simp [Space,Ax]) hm hc (contains L B) (sub L B)
    (by linarith [a.small.small]) a.index

theorem dual_min (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] (B : BCode)
    (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) {u : Space}
    (hu : Dual (E L B) u) (hn : u ≠ 0) : 64/100 < q u :=
  precode_dual_min _ _ hm hc hu hn

end Choice

end
end Leech24.Intermediate
