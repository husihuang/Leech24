import Leech24.ExponentList
import Leech24.PairRanges

/-!
# Closed chains for auxiliary theta inequalities
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

def expense (B : Band) (A : PairData) (l : List (ℚ × ℚ)) (t : ℝ) :=
  -(A.P (B.dist t) + (fits B l).value t)

def form (B : Band) (A : PairData) (l : List (ℚ × ℚ)) (r : ℤ) (z : Form) :=
  (Form.add r (A.pForm r (B.distForm r z)) ((fits B l).form r z)).neg

theorem expense_ok (B : Band) (A : PairData) (l : List (ℚ × ℚ)) :
    Form.Realizes (form B A l) (expense B A l) :=
  fun h => ((A.left_form (B.dist_ok h)).add ((fits B l).realizes h)).neg

theorem expense_cont (B : Band) (A : PairData) (l : List (ℚ × ℚ)) :
    Continuous (expense B A l) :=
  ((((Jet.series_continuous A.p).comp B.cont_dist).div_const _).add
    (Jet.series_continuous (fits B l).v |>.div_const _)).neg

def single (A : PairData) (w : ℕ) (l : List (ℚ × ℚ)) (B : Band) :=
  decide (B.a < B.b) && legal B l && Form.unitTest (form B A l) w

theorem single_ok (hc : single A w l B = true) (hl : B.a ≤ x) (hu : x ≤ B.b) :
    A.P x + response x l ≤ 0 := by
  simp only [single,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨t,ht,he⟩ := Band.covers hl hu hc.1.1 B.s
  change B.dist t = x at he
  subst x
  have hh := Form.on_unit (expense_ok B A l) (expense_cont B A l) hc.2 ht
  rw [expense,neg_nonneg] at hh
  exact (add_le_add le_rfl (fits_le hc.1.2 ht)).trans hh

def rangeTest (A : PairData) (w : ℕ) (l : List (ℚ × ℚ)) (a b : ℚ) (cs : List ℚ) :=
  decide (a < b) && chain (single A w l) true b a cs

theorem range_ok {cs : List ℚ} (hc : rangeTest A w l a b cs = true)
    (hl : (a:ℝ) ≤ x) (hu : x ≤ (b:ℝ)) : A.P x + response x l ≤ 0 := by
  rw [rangeTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hu.eq_or_lt with he|he
  · subst x
    obtain ⟨i,j,hi,hj,hk⟩ := last_band (by exact_mod_cast hc.1 : (a:ℝ) < b) hc.2
    exact single_ok hi hj.le hk
  obtain ⟨i,j,hi,hj,hk⟩ := chain_ok hc.2 hl he
  exact single_ok hi hj hk.le

end
end Leech24.Auxiliary
