import Leech24.CorrectionSum

/-!
# Clearing the only variable denominator in a band
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



structure Band where
  s : Bool
  a : ℚ
  b : ℚ

variable {a b g : ℚ} {d t : ℝ} {s : Bool}

namespace Band
variable {B : Band} {p : Plan}

def dist (B : Band) (t : ℝ) := (B.a:ℝ)+((B.b:ℝ)-B.a)*t

def x (B : Band) (t : ℝ) := axis B.s (B.dist t)

def l (B : Band) := if B.s then 8-B.a else 8+B.a
def r (B : Band) := if B.s then 8-B.b else 8+B.b

theorem x_line (B : Band) (t : ℝ) : B.x t = (B.l:ℝ) + ((B.r:ℝ)-B.l)*t := by
  cases B with
  | mk s a b => cases s <;> simp [x,l,r,axis,dist] <;> ring

theorem covers {a b : ℚ} (ha : (a:ℝ) ≤ d) (hb : d ≤ (b:ℝ)) (hs : a < b) (s : Bool) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (⟨s,a,b⟩:Band).dist t = d := by
  have hpos : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hs)
  refine ⟨(d-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr ha) hpos.le,?_⟩,?_⟩
  · rw [div_le_iff₀ hpos]; linarith
  simp only [dist,mul_div_cancel₀ _ hpos.ne']
  ring

def guard (B : Band) (p : Plan) :=
  decide (B.a < B.b) && clean B.a B.b 2 &&
    checkRamps B.a B.b 1 p.weights && Transfer.check p.gap B.a B.b

def den (B : Band) (t : ℝ) :=
  if 2 ≤ B.a then 1 else 1 + 2*Window.dev (B.x t)

def Z (B : Band) (p : Plan) := ramps B.a B.b 1 p.weights
def T (B : Band) (p : Plan) := p.tr.piece p.gap B.a B.s
def num (B : Band) (p : Plan) (t : ℝ) :=
  B.den t * ((p.k:ℝ)*height B.s + (B.T p).val (B.dist t) -
    (B.Z p).val (B.dist t)*(1-24*height B.s)) +
    (B.Z p).val (B.dist t)*23*(Window.dev (B.x t))^2

end Band
end
end Leech24.Radial
