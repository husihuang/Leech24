import Leech24.HeightSides
import Leech24.RelaxedBalance

/-!
# Eliminating height three under the relaxed bounds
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

theorem forced_side (hm : MinSq (L : Set V) 4) (hc : CoversSq (L : Set V) 2.000001)
    (hp : p ∈ cell L) {S : Set V} (hf : S.Finite) (hs : S ⊆ active L p) (hx : x ∈ S)
    {n : ℕ} (hn : n ≤ S.ncard) (y : V) {c b : ℝ} (hc0 : 0 ≤ c) (hb0 : 0 ≤ b)
    (hx' : c ≤ ⟪y,x-p⟫) (hall : ∀ v ∈ S, b ≤ ⟪y,v-p⟫)
    (hb : 0.49 ≤ b) (hy : q y ≤ 2.56) :
    c^2 + ((n : ℝ)-1)*b^2 ≤ (2 + (n:ℝ)*0.000001)*2.56 := by
  let s := hf.toFinset
  have hmem (v : V) : v ∈ s ↔ v ∈ S := Set.Finite.mem_toFinset _
  rw [Set.ncard_eq_toFinset_card _ hf] at hn
  have h₁ := sum_distinguished s ((hmem _).mpr hx) (fun v => ⟪y,v-p⟫^2)
    (pow_le_pow_left₀ hc0 hx' 2) (fun v hv => pow_le_pow_left₀ hb0 (hall v ((hmem _).mp hv)) 2)
  have h₂ := side (s := s) (y := y) (R := 2) (c := 0.000001) hm
    (fun v hv => by
      obtain ⟨ha,he⟩ := active_iff.mp (hs ((hmem _).mp hv))
      exact ⟨ha,by linarith only [he,cell_bound hc hp]⟩)
    le_rfl (by norm_num) (by norm_num) (fun v hv => hb0.trans (hall v ((hmem _).mp hv)))
  have hnum : (n:ℝ) ≤ s.card := by exact_mod_cast hn
  have hgap : 2.56*0.000001 ≤ b^2 := by nlinarith only [hb]
  have he := mul_nonneg (sub_nonneg.mpr hnum) (sub_nonneg.mpr hgap)
  have hu := mul_le_mul_of_nonneg_right hy
    (show 0 ≤ 2+(s.card:ℝ)*0.000001 by positivity)
  linarith only [h₁,h₂,he,hu]

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem height_three (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2.000001) (hy : Dual L y) (hw : w ∈ L) (hq : q w ≤ 8)
    (hh : ⟪y,w⟫ = 3) : 2.56 < q y := by
  by_contra! hr
  let B (v : V) := ⟪y,v⟫ ≤ 1
  have hB (v : V) (hv : v ∈ L) : B (w-v) ↔ ¬ B v := by
    unfold B
    rw [inner_sub_right, hh]
    constructor
    · intro h
      linarith
    · intro h
      linarith [(integer_gap (hy _ hv)).resolve_left h]
  obtain ⟨p, hp, hl, hh'⟩ := balanced hd hm hc hw hq B hB
  rcases le_total (1.5086 : ℝ) ⟪y,p⟫ with h | h
  · have h₀ : (0 : V) ∈ part L B p := ⟨active_zero L p, by simp [B]⟩
    have hside := forced_side hm hc hp.1.1 (part_finite hc B hp.1.1)
      (fun _ ha => ha.1) h₀ hl (-y) (by norm_num : (0 : ℝ) ≤ 1.5086)
      (by norm_num : (0 : ℝ) ≤ 0.5086)
      (by rw [inner_neg_left, inner_sub_right, inner_zero_right]; linarith)
      (fun x hx => by
        have hle : ⟪y,x⟫ ≤ 1 := hx.2
        rw [inner_neg_left, inner_sub_right]
        linarith) (by norm_num) (by rwa [q_neg])
    norm_num at hside
  · have hw' : w ∈ part L (fun x => ¬ B x) p :=
      ⟨face_active hw hp.1, by unfold B; linarith⟩
    have hside := forced_side hm hc hp.1.1 (part_finite hc (fun x => ¬ B x) hp.1.1)
      (fun _ ha => ha.1) hw' hh' y (by norm_num : (0 : ℝ) ≤ 1.4914)
      (by norm_num : (0 : ℝ) ≤ 0.4914)
      (by rw [inner_sub_right]; linarith)
      (fun x hx => by
        have hle := (integer_gap (hy x hx.1.1)).resolve_left hx.2
        rw [inner_sub_right]
        linarith) (by norm_num) hr
    linarith


end
end Leech24.Relaxed
