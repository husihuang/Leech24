import Leech24.BasicSkew

/-!
# Centered traces on the orthogonal complement of the distinguished axis
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Frame.Shell Extraction Symmetry Finset
variable {b : OrthonormalBasis Ax ℝ Space} {i : Ax} {d : Ax → ℝ}
variable {n k j : ℕ} {u h A K V G : ℝ}

theorem perpSpectrum_power (hi : d i = -u) (hn : n ≠ 0) :
    specPow (perpSpectrum d i u) n = ∑ k, (d k-u/23)^n - (-24*u/23)^n := by
  have he (k : Ax) : perpSpectrum d i u k ^ n =
      (d k-u/23)^n - if k=i then (-24*u/23)^n else 0 := by
    by_cases h : k=i
    · subst k
      rw [perpSpectrum_axis hi,zero_pow hn,if_pos rfl,hi,show -u-u/23 = -24*u/23 by ring,
        sub_self]
    simp [perpSpectrum,h]
  simp only [specPow,he,sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _)]

theorem perpSpectrum_sq (hd : ∑ i, d i = 0) (hi : d i = -u) :
    specPow (perpSpectrum d i u) 2 = 312*varD d - (24/23)*u^2 := by
  have he (x : ℝ) : (x-u/23)^2 = x^2 - (2*u/23)*x + (u/23)^2 := by ring
  rw [perpSpectrum_power hi (by decide),varD,specPow]
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hd,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card Ax = 24 from Fintype.card_fin _]
  push_cast; ring

theorem perpSpectrum_cube (hd : ∑ i, d i = 0) (hi : d i = -u) :
    specPow (perpSpectrum d i u) 3 =
      2184*thirdD d - (3/23)*312*u*varD d + (600/529)*u^3 := by
  have he (x : ℝ) : (x-u/23)^3 =
      x^3 - (3*u/23)*x^2 + (3*u^2/529)*x - (u/23)^3 := by ring
  rw [perpSpectrum_power hi (by decide),varD,thirdD,specPow,specPow]
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hd,
    sum_const,nsmul_eq_mul,card_univ,show Fintype.card Ax = 24 from Fintype.card_fin _]
  push_cast; ring

end
end Leech24.Rigidity
