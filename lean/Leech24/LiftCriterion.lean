import Leech24.LiftNumerator

/-!
# Both directions of (B0a), surjectivity and disjointness for fixed k
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {p k : ℤ} {g x : Space} {r a : ZVec}

def fiber (g : Space) (k : ℤ) (c : code N) (x : Space) :=
  x ∈ N ∧ ∃ z, x = k • g + half c.val + iv z

def divide (p : ℤ) (a : ZVec) := (((2*p:ℤ):ℝ)⁻¹) • iv a

theorem odd_ne (hp : Odd p) : ((2*p:ℤ):ℝ) ≠ 0 := by
  have he := Int.odd_iff.mp hp
  exact_mod_cast (show 2*p ≠ 0 by omega)

theorem scale_divide (hp : Odd p) (a : ZVec) : (2*p) • divide p a = iv a := by
  rw [divide,← Int.cast_smul_eq_zsmul ℝ,smul_smul,mul_inv_cancel₀ (odd_ne hp),one_smul]

theorem divide_scale (hp : Odd p) (h : (2*p) • x = iv a) : divide p a = x := by
  rw [divide,← h,← Int.cast_smul_eq_zsmul ℝ,smul_smul,inv_mul_cancel₀ (odd_ne hp),one_smul]

theorem divide_inj (hp : Odd p) : Function.Injective (divide p) := by
  intro v w h
  apply iv_injective
  rw [← scale_divide hp,← scale_divide hp,h]

theorem norm_divide (hp : Odd p) (a : ZVec) :
    ((2*p:ℤ):ℝ)^2 * q (divide p a) = (normNum a:ℝ) := by
  rw [← q_smul,Int.cast_smul_eq_zsmul,scale_divide hp,iv_norm]

theorem fiber_iff (hg : g ∈ N) (c : code N) :
    fiber g k c x ↔ ∃ z, x = k • g + half c.val + iv z ∧ half c.val + iv z ∈ N := by
  constructor
  · rintro ⟨hx,z,rfl⟩
    exact ⟨z,rfl,by simpa [add_assoc] using N.sub_mem hx (N.smul_mem k hg)⟩
  · rintro ⟨z,rfl,hz⟩
    exact ⟨by rw [add_assoc]; exact N.add_mem (N.smul_mem k hg) hz,z,rfl⟩

theorem ExactGrid.criterion (hN : ExactGrid N) (hp : Odd p) (hg : g ∈ N)
    (hr : p • g = iv r) (he : 2 ∣ tot r) (k : ℤ) (c : code N) (a : ZVec) :
    fiber g k c (divide p a) ↔ Legal p k r c a := by
  rw [fiber_iff hg]
  constructor
  · rintro ⟨z,hz,hmem⟩
    have ha : a = numerator p k r c.val z := by
      apply iv_injective
      rw [← scale_divide hp a,hz,num_scale hr]
    rw [ha,hN.legal_num hp he]
    exact hmem
  · intro h
    obtain ⟨z,rfl⟩ := coords_num.mp h.1
    exact ⟨z,divide_scale hp (num_scale hr k _ z),(hN.legal_num hp he k c z).mp h⟩

theorem ExactGrid.onto_lifts (hN : ExactGrid N) (hp : Odd p) (hg : g ∈ N)
    (hr : p • g = iv r) (he : 2 ∣ tot r) (k : ℤ) (c : code N)
    (hx : fiber g k c x) : ∃ a, Legal p k r c a ∧ divide p a = x := by
  obtain ⟨z,rfl,hz⟩ := (fiber_iff hg c).mp hx
  exact ⟨_,(hN.legal_num hp he k c z).mpr hz,divide_scale hp (num_scale hr k _ z)⟩

theorem fiber_word {c d : code N} (hc : fiber g k c x) (hd : fiber g k d x) : c = d := by
  obtain ⟨v,hv⟩ := hc.2
  obtain ⟨w,hw⟩ := hd.2
  refine Subtype.ext (half_unique (z := w-v) ?_)
  rw [map_sub]
  rw [show iv w = x - (k • g + half d.val) by rw [hw,add_sub_cancel_left], show iv v = x - (k • g + half c.val) by rw [hv,add_sub_cancel_left]]
  abel

end
end Leech24.Frame
