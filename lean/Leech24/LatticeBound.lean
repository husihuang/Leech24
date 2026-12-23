import Leech24.Projection

/-!
# The two-torsion estimate with intrinsic lattice hypotheses

Only D ≤ N, discreteness, full rank, evenness and covolume two for D
are needed for the Fourier argument. We make all cardinalities,
volumes, and the choice of representatives independent of the positive
definite form and the Gaussian frequencies.
-/

namespace Leech24
noncomputable section
open Gaussian Coordinates Representatives
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {D N : Submodule ℤ V} {X : Type*} [AddCommGroup X] [Fintype X]

namespace Projection
variable (p : Projection D N X)

theorem radical_iff (b : twoPart X) : b ∈ p.lifts.radical ↔ p.lifts.rep b ∈ p.lifts.gamma := by
  rw [p.lifts.mem_radical]
  constructor
  · exact fun h => ⟨b, h, 0, D.zero_mem, (add_zero _).symm⟩
  · rintro ⟨a, ha, z, hz, hb⟩
    have h : b = a := p.faithful b a (by rw [hb, add_sub_cancel_left]; exact hz)
    rw [h]
    exact ha

def radGroup (he : EvenSq (D : Set V)) : AddSubgroup (twoPart X) where
  carrier := ↑p.lifts.radical
  zero_mem' := by
    apply (p.radical_iff 0).mpr
    apply p.lifts.base_subset he
    exact (p.kernel (p.sectionMap 0)).mp (p.project_section 0)
  add_mem' := by
    intro b c hb hc
    obtain ⟨z, hz, ha⟩ := p.lifts.add b c
    apply (p.radical_iff (b + c)).mpr
    rw [ha]
    exact p.lifts.gamma_add he
      (p.lifts.gamma_add he ((p.radical_iff b).mp hb) ((p.radical_iff c).mp hc))
      (p.lifts.base_subset he hz)
  neg_mem' := by
    intro b hb
    rw [show -b = b from (eq_neg_of_add_eq_zero_left (twoPart.exp b)).symm]
    exact hb

theorem card_data (he : EvenSq (D : Set V)) :
    ∃ d ℓ : ℕ, Fintype.card (twoPart X) = 2 ^ d ∧ p.lifts.radical.card = 2 ^ ℓ ∧
      2 ^ d ∣ Fintype.card X ∧ ℓ ≤ d ∧ (d + ℓ) % 2 = 0 := by
  obtain ⟨d, hd⟩ := elementary_card (X := twoPart X) twoPart.exp
  obtain ⟨ℓ, hℓ⟩ := elementary_card (X := p.radGroup he)
    (fun b => Subtype.ext (twoPart.exp b.val))
  have heq : Nat.card (p.radGroup he) = p.lifts.radical.card := by
    change Nat.card (↥p.lifts.radical) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [heq] at hℓ
  rw [Nat.card_eq_fintype_card] at hd
  have hv := (twoPart X).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hd] at hv
  have hle := Finset.card_le_univ p.lifts.radical
  rw [hd, hℓ] at hle
  exact ⟨d, ℓ, hd, hℓ, hv, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle,
    TwoLifts.exponent_even he twoPart.exp hd hℓ⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [DiscreteTopology D] [IsZLattice ℝ D] [DiscreteTopology N]
    {ι : Type} [Fintype ι]

theorem bound (b : OrthonormalBasis ι ℝ V) (hc : Fintype.card ι = 24)
    (he : EvenSq (D : Set V)) (hD : ZLattice.covolume D = 2)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart X) = 2 ^ d) (hℓ : p.lifts.radical.card = 2 ^ ℓ)
    {a : ℝ} (ha : 0 < a) (f : ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    ‖oscillatoryTheta (ofONB b) r a f N‖ ≤
      (Fintype.card X : ℝ) * (1 / (2 : ℝ) ^ ((d + ℓ) / 2)) *
      (‖rootDet (Gaussian.spectrum a f r)‖ / (a ^ 12 * Real.sqrt (∏ i, r i))) *
      thetaK N p.lifts (ofONB b) (Gaussian.spectrum a f r) := by
  obtain ⟨A, e, hv⟩ := matrix_of_lattice b D
  obtain ⟨B, hB, hV⟩ := TwoLifts.gamma_volume he p.faithful p.sub p.lifts_mem hD hℓ b
  have hp := TwoLifts.exponent_even he twoPart.exp hd hℓ
  exact equation22 p.transversal e hB he hc (hv.trans hD) hd hℓ hV hp ha f hr

end Projection

/-- Intrinsic form. Here d, ℓ and the radical lift are chosen once for
all diagonalizations and frequencies. -/
theorem lattice_torsion_bound [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [DiscreteTopology D] [IsZLattice ℝ D] [DiscreteTopology N] [IsZLattice ℝ N]
    (hsub : D ≤ N) (he : EvenSq (D : Set V)) (hD : ZLattice.covolume D = 2) :
    let X := Projection.Quot D N
    letI : Finite X := Projection.finite_quotient hsub
    letI : Fintype X := Fintype.ofFinite X
    let p := Projection.canonical hsub
    ∃ d ℓ : ℕ, Fintype.card (twoPart X) = 2 ^ d ∧ p.lifts.radical.card = 2 ^ ℓ ∧
      2 ^ d ∣ Fintype.card X ∧ ℓ ≤ d ∧ (d + ℓ) % 2 = 0 ∧
      ∀ (b : OrthonormalBasis (Fin 24) ℝ V) (a f : ℝ) (r : Fin 24 → ℝ),
        0 < a → (∀ i, 0 < r i) →
        ‖oscillatoryTheta (ofONB b) r a f N‖ ≤
          (Fintype.card X : ℝ) * (1 / (2 : ℝ) ^ ((d + ℓ) / 2)) *
          (‖rootDet (Gaussian.spectrum a f r)‖ / (a ^ 12 * Real.sqrt (∏ i, r i))) *
          thetaK N p.lifts (ofONB b) (Gaussian.spectrum a f r) := by
  letI : Finite (Projection.Quot D N) := Projection.finite_quotient hsub
  letI : Fintype (Projection.Quot D N) := Fintype.ofFinite _
  let p := Projection.canonical hsub
  obtain ⟨d, ℓ, hd, hℓ, hdv, hle, hp⟩ := p.card_data he
  exact ⟨d, ℓ, hd, hℓ, hdv, hle, hp,
    fun b _ f _ ha hr => p.bound b (Fintype.card_fin _) he hD hd hℓ ha f hr⟩

end
end Leech24
