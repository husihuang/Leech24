import Leech24.HeightSides
import Leech24.RelaxedIncidence

/-!
# Choosing twenty-four contacts including the origin at a section vertex
-/
namespace Leech24.Relaxed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Voronoi Filter Metric Finset
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p u y d w x z : V} {a : ℝ}

variable {s : Finset V} {R c B : ℝ} {e : V → ℝ}

open Leech24.Dual
variable [FiniteDimensional ℝ V] [DiscreteTopology L]
variable {v : V}

def Sites (L : Submodule ℤ V) (p : V) (s : Finset V) :=
  p ∈ cell L ∧ s.card = 24 ∧ 0 ∈ s ∧ ∀ x ∈ s, x ∈ active L p

theorem section_sites (hd : finrank ℝ V = 24) (hc : CoversSq (L : Set V) 2.000001)
    (hs : (slice L y a).Nonempty) : ∃ p s, Sites L p s ∧ ⟪y,p⟫ = a := by
  obtain ⟨p,hp,_⟩ := max_at_vertex hc hs 0
  have hn := vertex_count hc hp
  have hf := active_finite hc hp.1.1
  let t := hf.toFinset
  have hmem (v : V) : v ∈ t ↔ v ∈ active L p := Set.Finite.mem_toFinset _
  have h0 := (hmem _).mpr (active_zero L p)
  rw [hd,Set.ncard_eq_toFinset_card _ hf] at hn
  have ht : 23 ≤ (t.erase 0).card := by
    rw [card_erase_of_mem h0]; exact Nat.sub_le_sub_right hn 1
  obtain ⟨r,hr,he⟩ := exists_subset_card_eq ht
  have hne : (0:V) ∉ r := fun h => notMem_erase _ _ (hr h)
  exact ⟨p,insert 0 r,⟨hp.1.1,by rw [card_insert_of_notMem hne,he],mem_insert_self _ _,
    fun x hx => (hmem _).mp ((insert_subset h0 (hr.trans (erase_subset _ _))) hx)⟩,hp.1.2⟩

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
theorem Sites.upper (h : Sites L p s) (hm : MinSq (L : Set V) 4)
    (hr : R ≤ 2) (hr' : 0 ≤ R) (hp : q p ≤ R+0.000001) (y : V) :
    ∑ x ∈ s, ⟪y,x-p⟫^2 ≤ q y*(2*R+24*0.000001) := by
  have hh (x) (hx : x ∈ s) : x ∈ L ∧ q (x-p) ≤ R+0.000001 := by
    obtain ⟨ha,he⟩ := active_iff.mp (h.2.2.2 x hx)
    exact ⟨ha,he.trans_le hp⟩
  have hg := sides hm hh hr hr' (by norm_num) y
  rw [h.2.1,Nat.cast_ofNat] at hg
  exact hg

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
theorem Sites.lower (h : Sites L p s) {b : ℝ}
    (ha : ⟪y,p⟫ = a) (hg : ∀ x ∈ L, b ≤ (⟪y,x⟫-a)^2) :
    a^2 + 23*b ≤ ∑ x ∈ s, ⟪y,x-p⟫^2 := by
  have hh := sum_distinguished s h.2.2.1 (fun x => ⟪y,x-p⟫^2) (c := a^2) (b := b)
    (by dsimp only; rw [inner_sub_right,inner_zero_right,ha,zero_sub,neg_sq])
    (fun x hx => by dsimp only; rw [inner_sub_right,ha]; exact hg x (h.2.2.2 x hx).1)
  norm_num [h.2.1] at hh
  exact hh

end
end Leech24.Relaxed
