import Leech24.LowTerm

/-!
# The mixed comparison for small two-primary index
-/
namespace Leech24.Isotropic
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Auxiliary
open Real (pi)
variable {t : ℝ} {u : Tone} {v r : ℚ} {xs : List Tone} {ys : List (ℚ × ℚ)}
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {n ℓ : ℕ}
variable {basis : OrthonormalBasis Ax ℝ Space} {z : Ax → ℝ}

theorem valid_sum (h : valid xs ys = true) (hC : Choice e n ℓ C)
    (hg : Diagonalizes e.P.toLinearMap basis z) :
    Spectrum.bound xs L ≤ 2^((n+ℓ)/2)*(budget:ℝ)*mixture (E L C) ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all only [valid,Bool.false_eq_true,Spectrum.bound,List.map_nil,
      List.sum_nil,mixture,mul_zero,le_refl]
  | cons u xs ih =>
    cases ys with
    | nil => simp [valid] at h
    | cons p ys =>
      obtain ⟨r,v⟩ := p
      rw [valid,Bool.and_eq_true] at h
      rw [mixture,mul_add]
      simpa only [Spectrum.bound,List.map_cons,List.sum_cons] using
        add_le_add (fits_one h.1 hC hg) (ih h.2)

variable {A : PairData} {R : Recipe} {j : ℕ}

def test (xs : List Tone) (A : PairData) (R : Recipe) (j : ℕ) :=
  valid xs R.l && ready R A j &&
  decide ((2:ℚ)^(j/2)*budget*bound R A j < 13600/100000)

theorem upper (hC : Choice e n ℓ C) (hD : Source (E L C) j (rho L)) (hj : n+ℓ = j)
    (hv : Spectrum.Valid xs) (hr : R.Verified A) (hc : test xs A R j = true) :
    Spectrum.value xs L / rho L < 13600/100000 := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨b,z,hg⟩ := gram_decomp e.P.toLinearMap
  have hs := valid_sum hc.1.1 hC hg
  rw [hj] at hs
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right ((hv.upper L).trans hs) (rho_pos L).le)
  rw [mul_div_assoc]
  have hp : 0 ≤ (budget:ℝ) := by norm_num [budget]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hD.equation29 hr hc.1.2) (by positivity))
  simpa using (Rat.cast_lt (K := ℝ)).mpr hc.2

end
end Leech24.Isotropic
