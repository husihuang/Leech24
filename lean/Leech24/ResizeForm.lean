import Leech24.ProjectiveForm

/-!
# Aligning degrees and denominators in rational arithmetic
-/
namespace Leech24.Cert
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Polynomial
namespace Form
open Code
variable {r : ℤ} {a b : Form} {f g : ℝ → ℝ} {t : ℝ} {w : ℕ}

def mul (a b : Form) : Form := ⟨a.num.mul b.num,a.den*b.den,a.deg+b.deg⟩
def pow (a : Form) (k : ℕ) : Form := ⟨a.num.pow k,a.den^k,a.deg*k⟩

def resize (a : Form) (r : ℤ) (d n : ℕ) : Code :=
  (a.num.mul (Code.lit ((d/a.den:ℕ):ℤ))).mul (((Code.lit 1).add (var r)).pow (n-a.deg))

def add (r : ℤ) (a b : Form) : Form :=
  let d := Nat.lcm a.den b.den
  let n := max a.deg b.deg
  ⟨(a.resize r d n).add (b.resize r d n),d,n⟩

def neg (a : Form) := (lit (-1)).mul a
def sub (r : ℤ) (a b : Form) := add r a b.neg

namespace Rep

theorem mul (ha : Rep r a f) (hb : Rep r b g) :
    Rep r (a.mul b) (fun t => f t * g t) := by
  obtain ⟨u,hu,eu⟩ := ha.represents
  obtain ⟨v,hv,ev⟩ := hb.represents
  refine ⟨Nat.mul_pos ha.pos hb.pos,_,hu.times hv,fun t ht => ?_⟩
  simp only [eu t ht,ev t ht,norm,Form.mul,Nat.cast_mul,pow_add]
  ring

theorem pow (ha : Rep r a f) (k : ℕ) : Rep r (a.pow k) (fun t => f t ^ k) := by
  obtain ⟨u,hu,eu⟩ := ha.represents
  refine ⟨Nat.pow_pos ha.pos,_,hu.power k,fun t ht => ?_⟩
  simp only [eu t ht,norm,Form.pow,Nat.cast_pow,pow_mul,mul_pow]

theorem resize (ha : Rep r a f) {d n : ℕ} (hd : a.den ∣ d) (hn : a.deg ≤ n) :
    ∃ u, Models r (a.resize r d n) u ∧
      ∀ t, 0 ≤ t → u t = (d:ℝ)*(1+t)^n * f t := by
  obtain ⟨u,hu,eu⟩ := ha.represents
  refine ⟨_,(hu.times (Models.lit _ _)).times
    (((Models.lit r 1).plus (Models.var r)).power (n-a.deg)),fun t ht => ?_⟩
  simp only [eu t ht,norm,Int.cast_natCast,Int.cast_one]
  have he : (a.den:ℝ) * ((d/a.den:ℕ):ℝ) = d := by exact_mod_cast Nat.mul_div_cancel' hd
  have hp : (1+t)^a.deg * (1+t)^(n-a.deg) = (1+t)^n := by rw [← pow_add,Nat.add_sub_of_le hn]
  conv_rhs => rw [← he,← hp]
  ring

end Rep
end Form

end
end Leech24.Cert
