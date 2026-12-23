import Leech24.ResizeForm
import Leech24.HornerCert

/-!
# Verified addition, subtraction and Horner evaluation
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
namespace Form
open Code
variable {r : ℤ} {a b : Form} {f g : ℝ → ℝ} {t : ℝ} {w : ℕ}

namespace Rep

theorem add (ha : Rep r a f) (hb : Rep r b g) :
    Rep r (Form.add r a b) (fun t => f t + g t) := by
  obtain ⟨u,hu,eu⟩ := ha.resize (Nat.dvd_lcm_left a.den b.den) (le_max_left a.deg b.deg)
  obtain ⟨v,hv,ev⟩ := hb.resize (Nat.dvd_lcm_right a.den b.den) (le_max_right a.deg b.deg)
  refine ⟨Nat.lcm_pos ha.pos hb.pos,_,hu.plus hv,fun t ht => ?_⟩
  rw [eu t ht,ev t ht,← mul_add]; rfl

theorem neg (ha : Rep r a f) : Rep r a.neg (fun t => -f t) := by
  apply ((lit r (-1)).mul ha).congr
  intro t _
  simp

theorem sub (ha : Rep r a f) (hb : Rep r b g) :
    Rep r (Form.sub r a b) (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg,Form.sub] using ha.add hb.neg

end Rep

def horner (r : ℤ) (x : Form) : List ℤ → Form
  | [] => lit 0
  | z::zs => add r (lit z) (x.mul (horner r x zs))

theorem Rep.horner (ha : Rep r a f) (l : List ℤ) :
    Rep r (Form.horner r a l) (fun t => series (f t) l) := by
  induction l with
  | nil => simpa only [Form.horner,series,Int.cast_zero] using Rep.lit r 0
  | cons z zs ih => exact (Rep.lit r z).add (ha.mul ih)

end Form

end
end Leech24.Cert
