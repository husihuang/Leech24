import Leech24.FrameSpectrum
import Leech24.ModelVolume
import Leech24.AxisDual

/-!
# Recovering the exact even-sum integral grid
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s z : ℝ} {t : Ax → ℝ} {f : Ax → Space} {p u : Space}
open Real (sqrt)
variable {L : Submodule ℤ Space}

def preimage (L : Submodule ℤ Space) (P : Space ≃L[ℝ] Space) :=
  ZLattice.comap ℝ L (P.trans Frame.scale).toLinearMap

theorem preimage_iff (L : Submodule ℤ Space) (P : Space ≃L[ℝ] Space) :
    Represents (preimage L P) P L := fun _ => Iff.rfl

theorem sourced_even (h : Sourced L f) (z : ZVec) (hz : 2 ∣ tot z) :
    sqrt 2 • synth f (iv z) ∈ L := by
  obtain ⟨w,hw,hi⟩ := h
  obtain ⟨k,hk⟩ := hz
  have he : (∑ i, z i • (sqrt 2 • f i + (1/2:ℝ) • w)) =
      sqrt 2 • synth f (iv z) + k • w := by
    simp only [← Int.cast_smul_eq_zsmul ℝ,smul_add,Finset.sum_add_distrib]
    congr 1
    · rw [synth_apply,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [iv_at,smul_comm]
    rw [← Finset.sum_smul,← Int.cast_sum,← tot_eq,hk,smul_smul]
    push_cast
    ring_nf
  have ha : (∑ i, z i • (sqrt 2 • f i + (1/2:ℝ) • w)) ∈ L :=
    Submodule.sum_mem _ fun i _ => L.smul_mem _ (hi i)
  rw [he] at ha
  exact (L.add_mem_iff_left (L.smul_mem k hw)).mp ha

theorem Prepared.exact_grid (a : Prepared f t s) (h : Sourced L f)
    (hm : MinSq (L : Set Space) 4) : ExactGrid (preimage L a.map) := by
  let N := preimage L a.map
  have he : Represents N a.map L := preimage_iff _ _
  have hh (z : ZVec) (hz : 2 ∣ tot z) : iv z ∈ N :=
    (he _).mpr (sourced_even h z hz)
  intro z
  refine ⟨?_,hh z⟩
  intro hz
  by_contra hn
  have hv : iv (z-unitZ 0) ∈ N := by
    apply hh
    rw [map_sub,show tot (unitZ 0) = 1 by simp [unitZ,tot_eq,Pi.single_apply]]
    omega
  rw [map_sub] at hv
  have hb : basisVec 0 ∈ N := (N.sub_mem_iff_right hz).mp hv
  have hnz : basisVec 0 ≠ 0 := by
    intro h0
    have hh := basis_at 0 0
    rw [h0] at hh; simp at hh
  have hx : 2 ≤ q (synth f (basisVec 0)) := he.large hm _ hb hnz
  rw [synth_basis,a.norm,a.first] at hx
  linarith [a.pos]

end
end Leech24.Extraction
