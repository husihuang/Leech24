import Leech24.RelaxedPenalty

/-!
# Excluding a twenty-fifth direction in the relaxed problem
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s t u v X Y Z z w D : ℝ}

theorem small_Z (hX : X = 24 - 2*Y) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hz : 0 ≤ z) (hu : z ≤ 0.210014)
    (hZ : z^2/(1+2*z) + (Y-z/(1+2*z))/20 - 23/1600 ≤ Z)
    (he : 0 ≤ energy X Y Z z) : 0.0025 ≤ Z := by
  by_contra! hn
  have h₁ : X ≤ 24 := by linarith
  have h₂ : Z ≤ 0.0025 := by linarith
  have h₃ : Y ≤ 1/2 := by
    linarith only [hZ,h₂,largest_y hz hu,(by positivity : 0 ≤ z^2/(1+2*z))]
  have ha : X*z^2 + 2*Y*z + Z ≤ 24*(0.210014)^2 + 2*(1/2)*(0.210014) + 0.0025 := by
    gcongr
  have hb := mul_le_mul_of_nonneg_left ha (extra_pos hz).le
  have hd := (extra_range hz hu).2
  unfold energy at he
  linarith only [he,hb,hd,pow_le_pow_left₀ hy h₃ 2,mul_le_mul_of_nonneg_left h₂ hx,h₁]

theorem rank_test (hs : 0 < s) (hs' : s ≤ 1/100)
    (hX : X = 24 - 2*Y) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hz : 0 ≤ z) (hu : z ≤ 0.210014)
    (hZ : z^2/(1+2*z) + (Y-z/(1+2*z))/20 - 23/1600 ≤ Z)
    (he : ∀ r : ℝ, 0 ≤ r → 2*r*proj X Y Z s - r^2 ≤ energy X Y Z z) : False := by
  have ha := small_Z hX hx hy hz hu hZ (by simpa using he 0 le_rfl)
  let k := max (P Y (loss z)) 0
  have hk : 0 ≤ k := le_max_right _ _
  have hshift : 0 ≤ shift X z := by
    unfold shift room; have := extra_pos hz; positivity
  have hb := he (shift X z+k) (add_nonneg hshift hk)
  have hm := mul_le_mul_of_nonneg_left (proj_mono (Y := Y) hs hs' hX hx hy ha)
    (show 0 ≤ 2*(shift X z+k) by positivity)
  have hd : k^2 ≤ k*(proj X Y Z (1/100) - shift X z) := by
    unfold k
    rcases le_total (P Y (loss z)) 0 with hh | hh
    · rw [max_eq_right hh]; simp
    rw [max_eq_left hh,sq]
    exact mul_le_mul_of_nonneg_left (penalty_lower hX hy hz hu hZ) hh
  obtain ⟨hw,hw'⟩ := loss_bounds hz hu
  have ht : G Y (loss z) < k^2 := strict_test hy hw hw'
  linarith only [hb,hm,hd,ht,energy_upper (Z := Z) hX hy hz hu]

end
end Leech24.Extraction.Flexible
