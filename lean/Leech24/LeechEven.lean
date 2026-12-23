import Leech24.LeechModel

/-!
# Evenness and the sharp minimum of the binary code construction
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real

structure Golay (C : Submodule (ZMod 2) Word) : Prop where
  one : (1:Word) ∈ C
  dist : ∀ c ∈ C, c ≠ 0 → 8 ≤ wt c
  doubly : ∀ c ∈ C, 4 ∣ wt c
  size : Nat.card C = 4096

variable {C : Submodule (ZMod 2) Word} {c d : Word} {N : Submodule ℤ Space}

theorem GoodCode.golay (h : GoodCode N) : Golay (code N) :=
  ⟨h.one,h.dist,fun _ => h.divisible_four,h.size⟩

theorem Golay.orth (hC : Golay C) (hc : c ∈ C) (hd : d ∈ C) : 2 ∣ meet c d := by
  have he := wt_add c d
  have ha := hC.doubly _ hc
  have hb := hC.doubly _ hd
  have hh := hC.doubly _ (C.add_mem hc hd)
  omega

theorem normNum_base (b : ℤ) (c : Word) :
    normNum (b • bits 1 + (2:ℤ) • bits c) = 24*b^2 + 4*(1+b)*wt c := by
  rw [normNum_shift,show normNum (bits c) = wt c from bits_self _]
  have hd : dot (b • bits 1) (bits c) = b * wt c := by
    simp [dot,wt,tot_eq,Finset.mul_sum]
  have hn : normNum (b • bits 1) = 24*b^2 := by
    simp [normNum_eq,Ax]
  rw [hd,hn]; ring

theorem normNum_leech (b : ℤ) (c : Word) (z : ZVec) :
    normNum (leechNum b c z) = 24*b^2 + 4*(1+b)*wt c + 8*b*tot z +
      16*(dot (bits c) z + normNum z) := by
  rw [leechNum,normNum_shift,normNum_base]
  have he : dot (b • bits 1 + (2:ℤ) • bits c) z = b*tot z + 2*dot (bits c) z := by
    simp [dot,tot_eq,Finset.mul_sum,← Finset.sum_add_distrib,add_mul,mul_assoc]
  rw [he]; ring

theorem Golay.even (hC : Golay C) : EvenSq (Leech C) := by
  rintro _ ⟨c,b,z,hc,_,hz,rfl⟩
  obtain ⟨k,hk⟩ := hC.doubly _ hc
  obtain ⟨w,hw⟩ := hz
  have hd : 16 ∣ normNum (leechNum b c z) := by
    rw [normNum_leech,hk,sub_eq_iff_eq_add.mp hw]
    exact ⟨2*b^2+(1+b)*k+b*w+dot (bits c) z+normNum z,by ring⟩
  obtain ⟨a,ha⟩ := hd
  have he := leech_norm_num b c z
  rw [ha] at he
  push_cast at he
  exact ⟨a,by linarith⟩

theorem Golay.inner_min (hC : Golay C) {x : Space} (hx : Inner C x) (hn : x ≠ 0) :
    2 ≤ q x := by
  obtain ⟨c,hc,z,hz,rfl⟩ := hx
  by_cases h : c = 0
  · subst c
    rw [half_zero,zero_add] at *
    exact grid_min _ ((iv_grid _).mpr hz) hn
  · have ht : (8:ℝ) ≤ wt c := by exact_mod_cast hC.dist c hc h
    linarith [norm_rep_lower c z]

theorem Golay.outer_min (hC : Golay C) {x : Space} (hx : Outer C x) : 2 ≤ q x := by
  obtain ⟨c,hc,z,hz,rfl⟩ := hx
  have hh : quarter 0 + half c + iv z = quarter c + iv (bits c + z) := by
    rw [quarter,quarter,half_zero,map_add,← half_double]
    abel
  rw [hh]
  apply quarter_nonzero
  intro he
  have hv := congrArg tot he
  rw [map_add,map_zero] at hv
  rw [Int.odd_iff] at hz
  have := hC.doubly _ hc
  unfold wt at *
  omega

theorem Golay.model_min (hC : Golay C) : MinSq (Model C) 2 := by
  rintro x (hx|hx) hn
  · exact hC.inner_min hx hn
  · exact hC.outer_min hx

theorem Golay.minimum (hC : Golay C) : MinSq (Leech C) 4 := by
  intro x hx hn
  let y := (√2)⁻¹ • x
  have he : √2 • y = x := by
    unfold y
    rw [smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  have hh := hC.model_min y ((model_iff C y).mpr (he.symm ▸ hx))
    (fun hy => hn (by rw [← he,hy,smul_zero]))
  rw [← he,q_smul,Real.sq_sqrt (by norm_num)]
  linarith

end
end Leech24.Frame
