import Leech24.SignCoordinates

/-!
# Reconstructing the two cosets of (D2) by a single orthogonal sign change
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def Inner (C : Submodule (ZMod 2) Word) (x : Space) :=
  ∃ c ∈ C, ∃ z, 2 ∣ tot z ∧ x = half c + iv z

def Outer (C : Submodule (ZMod 2) Word) (x : Space) :=
  ∃ c ∈ C, ∃ z, Odd (tot z) ∧ x = quarter 0 + half c + iv z

def Model (C : Submodule (ZMod 2) Word) : Set Space := {x | Inner C x ∨ Outer C x}

variable {N : Submodule ℤ Space} {x : Space} {d : Word} {z : ZVec}

theorem NoNearest.inner_model (h : NoNearest N) (hN : ExactGrid N)
    (hv : quarter d + iv z ∈ N) (hx : x ∈ N) (h₂ : x+x ∈ grid) :
    Inner (code N) (signIso d x) := by
  obtain ⟨a,ha,_⟩ := grid_iff.mp h₂
  obtain ⟨w,hx'⟩ := half_from_double ha
  have hc : red a ∈ code N := ⟨w,hx' ▸ hx⟩
  have ht : 2 ∣ tot (w+carry d (red a)) := by
    rw [← hN,map_add]
    convert N.sub_mem hx (h.half_in hN hv hc) using 1
    rw [hx']
    abel
  refine ⟨red a,hc,flipZ d w-carry d (red a),?_,?_⟩
  · rw [map_sub]
    rw [map_add] at ht
    have := flipZ_even d w
    omega
  · rw [hx',map_add,sign_half,sign_iv,map_sub]
    abel

theorem NoNearest.outer_model (h : NoNearest N) (hN : ExactGrid N)
    (hv : quarter d + iv z ∈ N) (hx : x ∈ N)
    (h₂ : x-(quarter d+iv z) + (x-(quarter d+iv z)) ∈ grid) :
    Outer (code N) (signIso d x) := by
  obtain ⟨c,hc,w,hw,he⟩ := h.inner_model hN hv (N.sub_mem hx hv) h₂
  refine ⟨c,hc,w+flipZ d z,?_,?_⟩
  · rw [map_add,Int.odd_iff]
    have := flipZ_even d z
    have := Int.odd_iff.mp (h.odd hN hv)
    omega
  · rw [map_sub,map_add,sign_iv,← sign_quarter d,sign_twice] at he
    rw [map_add,sub_eq_iff_eq_add.mp he]
    abel

theorem NoNearest.from_model (h : NoNearest N) (hN : ExactGrid N)
    (hv : quarter d + iv z ∈ N) (hx : x ∈ Model (code N)) : signIso d x ∈ N := by
  rcases hx with ⟨c,hc,w,hw,rfl⟩|⟨c,hc,w,hw,rfl⟩
  · rw [map_add,sign_half,sign_iv]
    exact N.add_mem (h.half_in hN hv hc) ((hN _).mpr (by have := flipZ_even d w; omega))
  · have ho : Odd (tot (flipZ d w)) := by
      rw [Int.odd_iff] at hw ⊢
      have := flipZ_even d w
      omega
    rw [map_add,map_add,sign_half,sign_iv,sign_quarter,add_right_comm]
    exact N.add_mem ((h.translate hN hv _).mpr ho) (h.half_in hN hv hc)

theorem dyadic_model {G : Type*} [AddCommGroup G] (p : Projection grid N G)
    (hn : Nat.card G = 8192) (hN : ExactGrid N) (hd : DistanceEight N)
    (h₄ : Doubles N) (h₈ : NoEight N) (h : NoNearest N) :
    ∃ d, ∀ x, x ∈ N ↔ signIso d x ∈ Model (code N) := by
  obtain ⟨v,hv,ho⟩ := h₈.four_exists p hN hd hn
  obtain ⟨d,z,rfl⟩ := h₄.nearest hv ho
  refine ⟨d,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · rcases two_cosets hN h₄ h₈ p hn hv ho hx with h₂|h₂
    · exact Or.inl (h.inner_model hN hv hx h₂)
    · exact Or.inr (h.outer_model hN hv hx h₂)
  · rw [← sign_twice d x]
    exact h.from_model hN hv hx

end
end Leech24.Frame
