import Leech24.SingleProduct

/-!
# Summing the fitted spectral estimates over a comparison row
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

open Auxiliary Frame Extraction
variable {p : Param} {u : Tone} {j : ℕ} {T H : ℚ} {pairs : List (Tone × Param)} {m : ℕ}
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {n ℓ : ℕ}
variable {basis : OrthonormalBasis Ax ℝ Space} {r : Ax → ℝ}

theorem Checked.bound (h : Checked j T H pairs) (hC : Choice e n ℓ C)
    (hD : Source (E L C) j (rho L)) (hj : n+ℓ = j) (hb : BookValid)
    (hg : Diagonalizes e.P.toLinearMap basis r)
    (hT : traceH e.P.toLinearMap ≤ (T:ℝ)) (hH : frobSq e.P.toLinearMap ≤ (H:ℝ)) :
    Spectrum.bound (pairs.map Prod.fst) L / rho L ≤ (total j T H pairs:ℝ) := by
  induction pairs with
  | nil => simp [Spectrum.bound,total]
  | cons z l ih =>
    rw [Checked] at h
    simpa only [Spectrum.bound,total,List.map_cons,List.sum_cons,add_div,Rat.cast_add] using
      add_le_add (h.1.estimate hC hD hj hb hg hT hH) (ih h.2)

theorem Group.upper (h : Group j T H pairs m)
    (hG : Spectrum.Valid (pairs.map Prod.fst)) (hC : Choice e n ℓ C)
    (hD : Source (E L C) j (rho L)) (hj : n+ℓ = j) (hb : BookValid)
    (hT : traceH e.P.toLinearMap ≤ (T:ℝ)) (hH : frobSq e.P.toLinearMap ≤ (H:ℝ)) :
    Spectrum.value (pairs.map Prod.fst) L / rho L ≤ (m:ℝ)/100000 := by
  obtain ⟨b,r,hg⟩ := gram_decomp e.P.toLinearMap
  apply (div_le_div_of_nonneg_right (hG.upper L) (rho_pos L).le).trans
  apply (h.all.bound hC hD hj hb hg hT hH).trans
  simpa using (Rat.cast_le (K := ℝ)).mpr h.finalBound

end
end Leech24.QuadraticFit
