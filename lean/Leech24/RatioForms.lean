import Leech24.LiftedWeight
import Leech24.EdgePiece
import Leech24.UnitTest

/-!
# Two low-degree tests for comparing the old and new angular weights
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Angle Radial Radial.Edge Cert
variable {x : ℝ} {l h : ℚ} {A B : Coefs}

def coord (x : ℝ) := 4+4*x
def G (A B : Coefs) (x : ℝ) :=
  (1.000066:ℝ) * A.atQ (coord x) * U.atQ (coord (x/fac)) * Z.atQ (coord (x/fac)) -
    B.atQ (coord (x/fac)) * U.atQ (coord x) * Z.atQ (coord x)
def H (x : ℝ) := (0.184:ℝ) * U.atQ (coord x) * Z.atQ (coord x) - VR.atQ (coord x)

def gForm (A B : Coefs) (r : ℤ) (z : Form) :=
  let d := Form.mapLine 4 4 r z
  let e := Form.mapLine 4 (320000/80001) r z
  let a := (((Form.rat (500033/500000)).mul (A.form r d)).mul (U.form r e)).mul (Z.form r e)
  let b := ((B.form r e).mul (U.form r d)).mul (Z.form r d)
  Form.sub r a b

def hForm (r : ℤ) (z : Form) :=
  let d := Form.mapLine 4 4 r z
  Form.sub r (((Form.rat (23/125)).mul (U.form r d)).mul (Z.form r d)) (VR.form r d)

theorem ln1 : Form.Realizes (Form.mapLine 4 4) coord := by
  intro r a f ht
  apply (Form.line_ok 4 4 ht).congr
  intro t _
  norm_num [coord]

theorem ln2 : Form.Realizes (Form.mapLine 4 (320000/80001)) (fun x => coord (x/fac)) := by
  intro r a f ht
  apply (Form.line_ok 4 (320000/80001) ht).congr
  intro t _
  norm_num [coord,fac]
  ring

theorem gOK (A B : Coefs) : Form.Realizes (gForm A B) (G A B) := by
  intro r a f ht
  have hd := ln1 ht
  have he := ln2 ht
  have ha := (((Form.Rep.rat r (500033/500000)).mul (A.correct hd)).mul (U.correct he)).mul
    (Z.correct he)
  have hb := ((B.correct he).mul (U.correct hd)).mul (Z.correct hd)
  apply (ha.sub hb).congr
  intro t _
  norm_num [G]

theorem hOK : Form.Realizes hForm H := by
  intro r a f ht
  have hd := ln1 ht
  apply ((((Form.Rep.rat r (23/125)).mul (U.correct hd)).mul (Z.correct hd)).sub
    (VR.correct hd)).congr
  intro t _
  norm_num [H]

def interval (l h : ℚ) (u : ℤ → Form → Form) :=
  Form.unitTest (fun r z => u r (Form.mapLine l (h-l) r z)) 1592

theorem interval_ok {u : ℤ → Form → Form} {f : ℝ → ℝ} (hn : l < h)
    (ht : Form.Realizes u f) (hc : Continuous f) (hv : interval l h u = true)
    (hl : l ≤ x) (hu : x ≤ h) : 0 ≤ f x := by
  have hp : 0 < ((h-l:ℚ):ℝ) := by exact_mod_cast sub_pos.mpr hn
  have ht' : (x-l)/((h-l:ℚ):ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hp.le,(div_le_iff₀ hp).mpr (by rw [Rat.cast_sub]; linarith)⟩
  have he : Form.Realizes (fun r z => u r (Form.mapLine l (h-l) r z))
      (fun t => f ((l:ℝ)+((h-l:ℚ):ℝ)*t)) :=
    fun hh => ht (Form.line_ok _ _ hh)
  have hi := Form.on_unit he (hc.comp (by fun_prop : Continuous
    (fun t : ℝ => (l:ℝ)+((h-l:ℚ):ℝ)*t))) hv ht'
  rwa [Function.comp_apply,mul_div_cancel₀ _ hp.ne',add_sub_cancel] at hi

end
end Leech24.Lifted
