import Leech24.AutGroup
import Leech24.FrobeniusBounds

/-!
# The binary sign subgroup acts by automorphisms
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

theorem model_aut {u : Rot} (hi : ∀ x, u (u x) = x)
    (hm : ∀ x, x ∈ Model polynomialCode → u x ∈ Model polynomialCode) :
    u ∈ group24 := by
  have step (x) (hx : x ∈ Standard.Λ) : u x ∈ Standard.Λ := by
    change _ ∈ star_golay.lattice at hx ⊢
    obtain ⟨y,hy,rfl⟩ := hx
    change y ∈ Model starCode at hy
    rw [← polynomial_eq] at hy
    have hz := hm y hy
    rw [polynomial_eq] at hz
    exact ⟨u y,hz,(map_smul u (sqrt 2) y).symm⟩
  intro x
  exact ⟨step x,fun h => (hi x) ▸ step _ h⟩

variable {d : Word}

theorem sign_inner (hd : d ∈ polynomialCode) {x} (hx : Frame.Inner polynomialCode x) :
    Frame.Inner polynomialCode (signIso d x) := by
  obtain ⟨c,hc,z,hz,rfl⟩ := hx
  refine ⟨c,hc,flipZ d z - carry d c,?_,?_⟩
  · rw [map_sub]
    exact dvd_sub (by simpa only [sub_add_cancel] using dvd_add (flipZ_even d z) hz)
      (polynomial_golay.orth hd hc)
  rw [map_add,sign_half,sign_iv,map_sub]; abel

theorem sign_shift (hd : d ∈ polynomialCode) :
    Outer polynomialCode (signIso d shift) := by
  refine ⟨d,hd,flipZ d (unitZ 0) - bits d,?_,?_⟩
  · have e := flipZ_even d (unitZ 0)
    have h := polynomial_golay.doubly d hd
    unfold wt at h
    rw [tot_unitZ] at e
    rw [Int.odd_iff,map_sub]; omega
  rw [shift,map_add,sign_quarter,sign_iv,map_sub,← half_double]
  simp only [quarter,show half 0 = 0 by simp]; abel

theorem aut_of_sign (hd : d ∈ polynomialCode) : signIso d ∈ group24 := by
  apply model_aut (sign_twice d)
  rintro x (hx|hx)
  · exact Or.inl (sign_inner hd hx)
  obtain ⟨y,hy,rfl⟩ := outer_iff.mp hx
  rw [map_add]
  exact polynomial_golay.model_add (Or.inr (sign_shift hd)) (Or.inl (sign_inner hd hy))

end
end Leech24.Symmetry
