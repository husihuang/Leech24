import Leech24.LiftCounts

/-!
# Congruences for squared lengths and the exponent spacing of (B6)
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {p k : ℤ} {r a b : ZVec} {c d : Word}

theorem normNum_shift (a z : ZVec) (t : ℤ) :
    normNum (a + t • z) = normNum a + 2*t*dot a z + t^2*normNum z := by
  simp only [normNum_eq,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem normNum_twice (a z : ZVec) : normNum (a + (z+z)) =
    normNum a + 4*(dot a z + normNum z) := by
  rw [← two_smul ℤ,normNum_shift]
  ring

theorem square_mod4 (v : ZVec) : 4 ∣ normNum v - wt (red v) := by
  obtain ⟨z,hz⟩ := split_red v
  have he := normNum_twice (bits (red v)) z
  rw [← hz,show normNum (bits (red v)) = wt (red v) from bits_self _] at he
  omega

theorem red_num (hp : Odd p) (k : ℤ) (r : ZVec) (c : Word) (z : ZVec) :
    red (numerator p k r c z) = c := by
  have h₁ (x : ZVec) : red ((2:ℤ) • x) = 0 := by
    rw [two_smul]; exact red_zero.mpr ⟨x,rfl⟩
  rw [numerator,map_add,map_add,mul_smul,mul_smul,h₁,h₁,zero_add,add_zero]
  obtain ⟨t,rfl⟩ := hp
  rw [add_smul,mul_smul,map_add,h₁,zero_add,one_smul,red_bits]

theorem coord_square (hp : Odd p) (ha : CoordOK p k r c a) :
    4 ∣ normNum a - wt c := by
  obtain ⟨z,rfl⟩ := coords_num.mp ha
  simpa only [red_num hp] using square_mod4 (numerator p k r c z)

theorem square_spacing (ha : CoordOK p k r c a) (hb : CoordOK p k r c b) :
    4*p ∣ normNum a - normNum b := by
  obtain ⟨z,hz⟩ := coords_num.mp ha
  obtain ⟨w,hw⟩ := coords_num.mp hb
  have he : a = b + (2*p) • (z-w) := by
    rw [hz,hw,numerator,numerator,smul_sub]
    abel
  rw [he,normNum_shift]
  exact ⟨dot b (z-w) + p*normNum (z-w),by ring⟩

theorem equal_layer_mod (hp : Odd p) {N : Submodule ℤ Space} {g : Space}
    (hr : p • g = iv r) {u v : Space} {c d : code N}
    (hu : fiber g k c u) (hv : fiber g k d v) (he : q u = q v) :
    4 ∣ wt c.val - wt d.val := by
  obtain ⟨z,rfl⟩ := hu.2
  obtain ⟨w,rfl⟩ := hv.2
  have hne : normNum (numerator p k r c.val z) = normNum (numerator p k r d.val w) := by
    have hq := congrArg (fun x : ℝ => ((2*p:ℤ):ℝ)^2 * x) he
    simp only [← q_smul,Int.cast_smul_eq_zsmul,num_scale hr,iv_norm,Int.cast_inj] at hq
    exact hq
  have h₁ := square_mod4 (numerator p k r c.val z)
  have h₂ := square_mod4 (numerator p k r d.val w)
  rw [red_num hp] at h₁ h₂
  omega

end
end Leech24.Frame
