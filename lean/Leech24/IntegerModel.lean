import Leech24.RadixEquality

/-!
# A verified interpretation of encoded polynomials over the reals
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
variable {P Q A B : ℤ[X]} {x y r : ℤ} {n m k : ℕ}

namespace Code
variable {a b c : Code} {f g u : ℝ → ℝ}

def Models (r : ℤ) (a : Code) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℤ[X], Sound r a P ∧ ∀ t, P.eval₂ (Int.castRingHom ℝ) t = f t

namespace Models

theorem lit (r z : ℤ) : Models r (Code.lit z) (fun _ => (z:ℝ)) :=
  ⟨_,Sound.lit _ _,fun _ => by rw [eval₂_C]; rfl⟩
theorem var (r : ℤ) : Models r (Code.var r) (fun t => t) :=
  ⟨_,Sound.var _,fun _ => by simp⟩

theorem plus (ha : Models r a f) (hb : Models r b g) :
    Models r (a.add b) (fun t => f t+g t) := by
  obtain ⟨P,hp,ep⟩ := ha
  obtain ⟨Q,hq,eq⟩ := hb
  exact ⟨_,hp.add hq,fun t => by rw [eval₂_add,ep,eq]⟩

theorem minus (ha : Models r a f) (hb : Models r b g) :
    Models r (a.sub b) (fun t => f t-g t) := by
  obtain ⟨P,hp,ep⟩ := ha
  obtain ⟨Q,hq,eq⟩ := hb
  exact ⟨_,hp.sub hq,fun t => by rw [eval₂_sub,ep,eq]⟩

theorem times (ha : Models r a f) (hb : Models r b g) :
    Models r (a.mul b) (fun t => f t*g t) := by
  obtain ⟨P,hp,ep⟩ := ha
  obtain ⟨Q,hq,eq⟩ := hb
  exact ⟨_,hp.mul hq,fun t => by rw [eval₂_mul,ep,eq]⟩

theorem power (ha : Models r a f) (n : ℕ) : Models r (a.pow n) (fun t => f t^n) := by
  obtain ⟨P,hp,ep⟩ := ha
  exact ⟨_,hp.pow n,fun t => by rw [eval₂_pow,ep]⟩

theorem change (ha : Models r a f) (he : ∀ t, f t = g t) : Models r a g :=
  (funext he : f = g) ▸ ha

theorem equal (ha : Models r a f) (hb : Models r b g) (h : agree r a b = true) (t : ℝ) :
    f t = g t := by
  obtain ⟨P,hp,ep⟩ := ha
  obtain ⟨Q,hq,eq⟩ := hb
  rw [← ep,← eq,hp.eq hq h]

end Models
end Code

end
end Leech24.Cert
