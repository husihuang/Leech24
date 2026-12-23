import Leech24.FrobeniusBounds

/-!
# Changing representatives on the integer torus
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def ModIn (N : Submodule ℤ Space) (x : Space) := ∃ z, x + iv z ∈ N

variable {N : Submodule ℤ Space} {x y : Space} {d c : Word}

theorem ModIn.of_mem (hx : x ∈ N) : ModIn N x := ⟨0,by simpa using hx⟩

theorem ModIn.add (hx : ModIn N x) (hy : ModIn N y) : ModIn N (x+y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  exact ⟨u+v,by rw [map_add,add_add_add_comm]; exact N.add_mem hu hv⟩

theorem ModIn.sub (hx : ModIn N x) (hy : ModIn N y) : ModIn N (x-y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨u-v,?_⟩
  rw [map_sub,show x-y+(iv u-iv v)=x+iv u-(y+iv v) by abel]
  exact N.sub_mem hu hv

theorem ModIn.iv (N : Submodule ℤ Space) (z : ZVec) : ModIn N (Frame.iv z) :=
  ⟨-z,by simp⟩

theorem ModIn.shift (hx : ModIn N x) (z : ZVec) : ModIn N (x+Frame.iv z) :=
  hx.add (ModIn.iv _ _)

theorem ModIn.double (hN : ExactGrid N) (hx : ModIn N x) : x+x ∈ N := by
  obtain ⟨u,hu⟩ := hx
  have he := N.sub_mem (N.add_mem hu hu) (hN.sub (double_grid u))
  rwa [add_add_add_comm,add_sub_cancel_right] at he

theorem ModIn.half (hc : c ∈ code N) : ModIn N (Frame.half c) := hc

theorem ModIn.sign_half (hc : c ∈ code N) (d : Word) :
    ModIn N (signIso d (Frame.half c)) := by
  rw [Frame.sign_half]
  exact (ModIn.half hc).sub (ModIn.iv _ _)

theorem ModIn.alternative (hN : ExactGrid N) (hx : ModIn N x) (hn : x ∉ N)
    {w : ZVec} (hw : Odd (tot w)) : x + Frame.iv w ∈ N := by
  obtain ⟨u,hu⟩ := hx
  have he : ¬ 2 ∣ tot u := by
    intro h; exact hn (by simpa using N.sub_mem hu ((hN _).mpr h))
  rw [hN.competing _ hu]
  rw [Int.odd_iff] at hw
  omega

theorem ModIn.plus_axis (hN : ExactGrid N) (hx : ModIn N (signIso d x))
    (hn : signIso d x ∉ N) (i : Ax) : signIso d (x+basisVec i) ∈ N := by
  rw [map_add,basisVec,Frame.sign_iv]
  apply hx.alternative hN hn
  rw [Int.odd_iff]
  have ht := flipZ_even d (unitZ i)
  rw [tot_unitZ] at ht
  omega

theorem ModIn.minus_axis (hN : ExactGrid N) (hx : ModIn N (signIso d x))
    (hn : signIso d x ∉ N) (i : Ax) : signIso d (x-basisVec i) ∈ N := by
  rw [map_sub,basisVec,Frame.sign_iv,sub_eq_add_neg,← map_neg]
  apply hx.alternative hN hn
  rw [Int.odd_iff,map_neg]
  have ht := flipZ_even d (unitZ i)
  rw [tot_unitZ] at ht
  omega

end
end Leech24.Frame
