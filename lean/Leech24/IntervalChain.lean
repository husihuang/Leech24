import Leech24.FormDomain

/-!
# Certified chains of intervals including the final ray
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
namespace Form
open Code
variable {r : ℤ} {a b : Form} {f g : ℝ → ℝ} {t : ℝ} {w : ℕ}
def test (w : ℕ) (a : Form) := Code.test w a.num

def intervals (φ : ℤ → Form → Form) (w : ℕ) (l : ℚ) : List ℚ → Bool
  | [] => test w (φ (radix w) (last (radix w) l))
  | u::us => test w (φ (radix w) (line (radix w) l u)) && intervals φ w u us

def Realizes (φ : ℤ → Form → Form) (f : ℝ → ℝ) :=
  ∀ {r : ℤ} {a : Form} {g : ℝ → ℝ}, Rep r a g → Rep r (φ r a) (fun t => f (g t))

theorem intervals_ok {φ : ℤ → Form → Form} {l : ℚ} {l' : List ℚ}
    (he : Realizes φ f) (hc : intervals φ w l l' = true)
    {x : ℝ} (hx : l ≤ x) : 0 ≤ f x := by
  induction l' generalizing l with
  | nil => exact closed_ray (he (Rep.last (radix w) l)) hc hx
  | cons y ys ih =>
    rw [intervals,Bool.and_eq_true] at hc
    rcases le_or_gt (y:ℝ) x with h|h
    · exact ih hc.2 h
    exact open_interval (he (Rep.line (radix w) l y)) hc.1 hx h

theorem interval_closed {l u : ℚ} {φ : ℤ → Form → Form}
    (he : Realizes φ f) (hf : Continuous f)
    (hc : test w (φ (radix w) (line (radix w) l u)) = true)
    (hu : l < u) {x : ℝ} (hx : l ≤ x) (hy : x ≤ u) : 0 ≤ f x := by
  have hi : Set.Ico (l:ℝ) (u:ℝ) ⊆ {t | 0 ≤ f t} :=
    fun _ ht => open_interval (he (Rep.line (radix w) l u)) hc ht.1 ht.2
  have hh := closure_minimal hi (isClosed_le continuous_const hf)
  rw [closure_Ico (by exact_mod_cast hu.ne : (l:ℝ) ≠ u)] at hh
  exact hh ⟨hx,hy⟩

def hornerNeg (l : List ℤ) (r : ℤ) (a : Form) := (horner r a l).neg

theorem horner_ok (l : List ℤ) :
    Realizes (fun r a => horner r a l) (fun x => series x l) :=
  fun ha => ha.horner l

theorem horner_neg (l : List ℤ) :
    Realizes (hornerNeg l) (fun x => -series x l) :=
  fun ha => (ha.horner l).neg

end Form

end
end Leech24.Cert
