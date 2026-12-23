import Leech24.LayerCheck

/-!
# All 77 rational certificates, checked by reduction in the Lean kernel
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

def squaredLength (p : ℤ) (s : ℕ) : ℚ := (s:ℚ) / ((2*p:ℤ):ℚ)^2
def firstLayer (p : ℤ) : ℕ := if p=3 then 42 else 224

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem three_prices : ∀ i : Fin 12,
    PriceOK (squaredLength 3 (42+2*i.val)) (data3 (42+2*i.val)) := by decide +kernel

theorem seven_prices : ∀ i : Fin 65,
    PriceOK (squaredLength 7 (224+2*i.val)) (data7 (224+2*i.val)) := by decide +kernel

theorem layer_prices {p : ℤ} (hp : Small p) {s : ℕ}
    (hl : firstLayer p ≤ s) (hu : s ≤ cutoff p) (he : 2 ∣ s) :
    PriceOK (squaredLength p s) (layerData p s) := by
  rcases hp with rfl|rfl
  · rw [show firstLayer 3 = 42 by decide] at hl
    rw [show cutoff 3 = 64 by decide] at hu
    let i : Fin 12 := ⟨(s-42)/2,by omega⟩
    rw [show s = 42+2*i.val by dsimp [i]; omega]
    exact three_prices i
  · rw [show firstLayer 7 = 224 by decide] at hl
    rw [show cutoff 7 = 352 by decide] at hu
    let i : Fin 65 := ⟨(s-224)/2,by omega⟩
    rw [show s = 224+2*i.val by dsimp [i]; omega]
    exact seven_prices i
end
end Leech24.Frame
