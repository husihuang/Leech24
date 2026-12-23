import Leech24.AuxiliaryRates
import Leech24.Equation27

/-!
# Three closed intervals including both weight discontinuities
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

structure Recipe where
  b : ℚ
  z : ℚ
  v : ℚ
  l : List (ℚ × ℚ)

namespace Recipe
variable {R : Recipe}

def near (R : Recipe) := 4/R.b
def mid (R : Recipe) := 16/3/R.b
def high (R : Recipe) := 8/R.b
def exps (R : Recipe) (c : ℚ) := (Band.rate,c)::rates R.b R.l

def check (R : Recipe) (u : ℚ) :=
  decide (0 < R.b) && decide (u = 64/100*R.b) && decide (R.v ≤ 0) &&
    decide (R.high ≤ 38) && decide (total R.l = 1) && decreasing R.b R.l

def Segment (R : Recipe) (A : PairData) (c a b : ℚ) :=
  ∀ x : ℝ, a ≤ x → x ≤ b → A.P x + (c:ℝ)*exp (p₀*x) + response x (rates R.b R.l) ≤ 0

structure Verified (R : Recipe) (A : PairData) : Prop where
  pair : A.Good 38 (64/100*R.b) 1
  pos : 0 < (R.b:ℝ)
  sign : (R.v:ℝ) ≤ 0
  last : (R.high:ℝ) ≤ 38
  norm : total R.l = 1
  decay : decreasing R.b R.l = true
  s₁ : R.Segment A (R.z+R.v) R.near R.mid
  s₂ : R.Segment A R.z R.mid R.high
  s₃ : R.Segment A 0 R.high 38

theorem segment_of_range {cs : List ℚ} (hc : rangeTest A w (R.exps c) a b cs = true) :
    R.Segment A c a b := by
  intro x hx hu
  have hh := range_ok hc hx hu
  rw [exps,response,Band.cast_rate,← add_assoc] at hh
  exact hh

theorem of_tests {i j k : List ℚ} (hp : A.Good 38 u 1) (hc : R.check u = true)
    (h₁ : rangeTest A w (R.exps (R.z+R.v)) R.near R.mid i = true)
    (h₂ : rangeTest A w (R.exps R.z) R.mid R.high j = true)
    (h₃ : rangeTest A w (R.exps 0) R.high 38 k = true) : R.Verified A := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨h₄,hu⟩,hv⟩,hh⟩,ht⟩,hd⟩
  rw [hu] at hp
  exact ⟨hp,by exact_mod_cast h₄,by exact_mod_cast hv,by exact_mod_cast hh,ht,hd,
    segment_of_range h₁,segment_of_range h₂,segment_of_range h₃⟩

end Recipe
end
end Leech24.Auxiliary
