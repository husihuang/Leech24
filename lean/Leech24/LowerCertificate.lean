import Leech24.SlopeTable

/-!
# The certified lower estimate with the tail already deducted
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

open Frame Extraction Angle Spectrum
variable {m : Slope} {b : ℕ}

def piBound : ℚ := 3141592653589794/1000000000000000
theorem cast_piBound : (piBound:ℝ) = p₁ := by norm_num [piBound,p₁]

def lowerTest (p : Plan) (A : PairData) (G : List Tone) (c : ℚ) (m : Slope) (b : ℕ) :=
  G.all Tone.good && decide (0 < A.H0) &&
  decide (0 < offset G - A.P0 + p.k*33554430 + c*m.alpha) &&
  decide (tail G*(4*piBound)^12*2 < 1/100000) &&
  decide ((b:ℚ)/100000 ≤ A.H0 - c*m.beta - tail G*(4*piBound)^12*2)

structure LowerData (p : Plan) (A : PairData) (G : List Tone)
    (c : ℚ) (m : Slope) (b : ℕ) : Prop where
  positive : 0 < A.H 0
  valid : Spectrum.Valid G
  intercept : 0 < (offset G:ℝ) - A.P 0 + p.k*33554430 + c*m.alpha
  small : (tail G:ℝ)*(4*p₁)^12*2 < 1/100000
  limit : (b:ℝ)/100000 ≤ A.H 0 - c*m.beta - (tail G:ℝ)*(4*p₁)^12*2

theorem lower_data (hc : lowerTest p A G c m b = true) :
    LowerData p A G c m b := by
  simp only [lowerTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨hv,hp⟩,hi⟩,hs⟩,hl⟩
  refine ⟨?_,valid_of_all hv,?_,?_,?_⟩
  · rw [← A.real_H0]
    exact_mod_cast hp
  · simpa [PairData.real_P0] using (Rat.cast_lt (K := ℝ)).mpr hi
  · simpa [cast_piBound] using (Rat.cast_lt (K := ℝ)).mpr hs
  · simpa [cast_piBound,PairData.real_H0] using (Rat.cast_le (K := ℝ)).mpr hl
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem LowerData.conclusion (h : LowerData p A G c m b) (hf : WindowFit p A G c)
    (ht : m.test = true) (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (ha : AngleBound L) (hg : Switch.Gap L p.gap) :
    (b:ℝ)/100000 ≤ Spectrum.value G L / rho L := by
  have hr := rho_pos L
  rw [le_div_iff₀ hr]
  have hu := hf.eq32 h.valid hm hc hg h.positive.le (Slope.bound ht ha)
  linarith only [h.intercept,hu,mul_le_mul_of_nonneg_left h.limit hr.le]

end
end Leech24.Radial
