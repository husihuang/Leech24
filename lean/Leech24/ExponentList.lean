import Leech24.PackedJet
import Leech24.BandChain

/-!
# Certified signed sums of exponential polynomials
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

def response (x : ℝ) : List (ℚ × ℚ) → ℝ
  | [] => 0
  | (r,v)::l => (v:ℝ)*exp ((r:ℝ)*x) + response x l

def fit (B : Band) (r v : ℚ) :=
  Radial.pack ((Wave.real r).jet B.a (B.b-B.a)) v (decide (0 ≤ v))

def fits (B : Band) : List (ℚ × ℚ) → Packed
  | [] => ⟨[],1⟩
  | (r,v)::l => (fit B r v).add (fits B l)

def legal (B : Band) (l : List (ℚ × ℚ)) :=
  l.all fun p => (Wave.real p.1).valid B.a (B.b-B.a)

theorem fit_pos (B : Band) (r v : ℚ) : 0 < (fit B r v).d := pack_pos _ _ _

theorem fits_pos (B : Band) (l : List (ℚ × ℚ)) : 0 < (fits B l).d := by
  induction l with
  | nil => exact Nat.one_pos
  | cons p l ih => exact Nat.lcm_pos (fit_pos _ _ _) ih

theorem fit_le {r v : ℚ} (hc : (Wave.real r).valid B.a (B.b-B.a) = true)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (v:ℝ)*exp ((r:ℝ)*B.dist t) ≤ (fit B r v).value t := by
  have he := Wave.enclosure hc ht
  rw [Rat.cast_sub,Wave.real_eval] at he
  rw [fit,pack_value]
  by_cases hv : 0 ≤ v
  · rw [decide_eq_true hv]
    exact mul_le_mul_of_nonneg_left he.2 (by exact_mod_cast hv)
  rw [decide_eq_false hv]
  exact mul_le_mul_of_nonpos_left he.1 (by exact_mod_cast (not_le.mp hv).le)

theorem fits_le (hc : legal B l = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    response (B.dist t) l ≤ (fits B l).value t := by
  induction l with
  | nil => simp [response,fits,Packed.value,Code.series]
  | cons p l ih =>
    obtain ⟨r,v⟩ := p
    rw [legal,List.all_cons,Bool.and_eq_true] at hc
    rw [response,fits,Packed.add_ok (fit_pos _ _ _) (fits_pos _ _)]
    exact add_le_add (fit_le hc.1 ht) (ih hc.2)

end
end Leech24.Auxiliary
