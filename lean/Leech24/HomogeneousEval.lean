import Leech24.IntervalChain

/-!
# Fast homogeneous Horner evaluation without intermediate division
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
namespace Form
open Code
variable {r : ℤ} {a b : Form} {f g : ℝ → ℝ} {t : ℝ} {w : ℕ}


def hom (a b : Code) : List ℤ → Code × Code
  | [] => (Code.lit 0,Code.lit 1)
  | z::l =>
    let v := hom a b l
    ((a.mul v.1).add ((Code.lit z).mul v.2),b.mul v.2)

def denCode (r : ℤ) (a : Form) :=
  (Code.lit (a.den:ℤ)).mul (((Code.lit 1).add (var r)).pow a.deg)

def width (l : List ℤ) := l.length - 1

def eval (r : ℤ) (a : Form) (l : List ℤ) : Form :=
  ⟨(hom a.num (denCode r a) l).1,a.den^(width l),a.deg*width l⟩

theorem den_model (r : ℤ) (a : Form) : Models r (denCode r a) (norm a) := by
  apply Models.change ((Models.lit r (a.den:ℤ)).times
    (((Models.lit r 1).plus (Models.var r)).power a.deg))
  intro t
  simp [norm]

theorem hom_pow (r : ℤ) (a : Form) (l : List ℤ) :
    Models r (hom a.num (denCode r a) l).2 (fun t => a.norm t ^ l.length) := by
  induction l with
  | nil => simpa [hom] using Models.lit r 1
  | cons z l ih =>
    apply ((den_model r a).times ih).change
    intro t
    rw [List.length_cons,pow_succ']

theorem Rep.eval (ha : Rep r a f) (l : List ℤ) :
    Rep r (Form.eval r a l) (fun t => series (f t) l) := by
  have hn (l : List ℤ) (t : ℝ) :
      (Form.eval r a l).norm t = a.norm t ^ width l := by
    simp only [Form.eval,norm,Nat.cast_pow,pow_mul,mul_pow]
  induction l with
  | nil =>
    refine ⟨Nat.pow_pos ha.pos,_,Models.lit r 0,fun t _ => ?_⟩
    simp [series]
  | cons z l ih =>
    obtain ⟨u,hu,eu⟩ := ha.represents
    obtain ⟨v,hv,ev⟩ := ih.represents
    refine ⟨Nat.pow_pos ha.pos,_,(hu.times hv).plus ((Models.lit r z).times (hom_pow r a l)),
      fun t ht => ?_⟩
    rw [eu t ht,ev t ht,hn,hn,series]
    cases l with
    | nil => simp [series,width]
    | cons c l =>
      simp only [width,List.length_cons,Nat.add_sub_cancel]
      rw [pow_succ]
      ring

theorem eval_ok (l : List ℤ) :
    Realizes (fun r a => Form.eval r a l) (fun x => series x l) :=
  fun ha => ha.eval l

end Form

end
end Leech24.Cert
