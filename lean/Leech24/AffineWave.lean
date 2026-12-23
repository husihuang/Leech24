import Leech24.JetBounds

/-!
# A complex phase affine in the radial variable
-/
namespace Leech24.Enclose
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Complex (I)
open Cert
variable {x y n d e : ℤ} {z u v : ℂ} {t : ℝ}

structure Wave where
  g : ℚ
  j : ℚ
  p : ℚ

namespace Wave
variable {f : Wave} {l h : ℚ}

def arg (f : Wave) (x : ℝ) : ℂ :=
  (f.g:ℂ)*x + ((f.j:ℂ)*x + f.p)*I

def eval (f : Wave) (x : ℝ) := (Complex.exp (f.arg x)).re

def start (f : Wave) (l : ℚ) : Input := ⟨f.g*l,f.j*l+f.p⟩
def delta (f : Wave) (h : ℚ) : Input := ⟨f.g*h,f.j*h⟩

def jet (f : Wave) (l h : ℚ) := (f.start l).jet (f.delta h)
def valid (f : Wave) (l h : ℚ) := (f.start l).valid (f.delta h)

theorem argument (f : Wave) (l h : ℚ) (t : ℝ) :
    (f.start l).val + (f.delta h).val*t = f.arg ((l:ℝ) + h*t) := by
  simp [Input.val,start,delta,arg]
  ring

theorem enclosure (hc : f.valid l h = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (f.jet l h).value false t ≤ f.eval ((l:ℝ) + h*t) ∧
    f.eval ((l:ℝ) + h*t) ≤ (f.jet l h).value true t := by
  have he := Jet.segment (q := f.start l) (s := f.delta h) hc ht
  rw [Input.exactRe,argument] at he
  exact he

def real (a : ℚ) : Wave := ⟨a,0,0⟩

theorem real_eval (a : ℚ) (x : ℝ) : (real a).eval x = Real.exp (a*x) := by
  simp [eval,arg,real]
  rw [← Complex.ofReal_re (Real.exp _),Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_ratCast]

end Wave
end
end Leech24.Enclose
