import Leech24.Tone

/-!
# Summing polynomial coefficients before homogeneous evaluation
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

open Cert.Code
structure Packed where
  v : List ℤ
  d : ℕ

namespace Packed
variable {f g : Packed}

def value (f : Packed) (x : ℝ) := series x f.v / f.d

def join (c d : ℤ) : List ℤ → List ℤ → List ℤ
  | [],u => u.map (d*·)
  | v,[] => v.map (c*·)
  | a::l,b::k => (c*a+d*b)::join c d l k

def add (f g : Packed) : Packed :=
  let d := Nat.lcm f.d g.d
  ⟨join (d/f.d:ℕ) (d/g.d:ℕ) f.v g.v,d⟩

def form (f : Packed) (r : ℤ) (z : Form) :=
  (Form.eval r z f.v).mul (Form.rat (f.d:ℚ)⁻¹)

theorem realizes (f : Packed) : Form.Realizes f.form f.value := by
  intro r a g h
  apply ((h.eval f.v).mul (Form.Rep.rat _ (f.d:ℚ)⁻¹)).congr
  intro t _
  simp [value,div_eq_mul_inv]

theorem scale_list (l : List ℤ) (c : ℤ) (x : ℝ) :
    series x (l.map (c*·)) = (c:ℝ)*series x l := by
  induction l with
  | nil => simp [series]
  | cons a l ih => simp [series,ih]; ring

theorem join_ok (l k : List ℤ) (c d : ℤ) (x : ℝ) :
    series x (join c d l k) = (c:ℝ)*series x l + (d:ℝ)*series x k := by
  induction l generalizing k with
  | nil => simp [series,join,scale_list]
  | cons a l ih =>
    cases k with
    | nil => rw [join,scale_list] <;> simp [series]
    | cons b k => simp only [join,series,Int.cast_add,Int.cast_mul,ih]; ring

theorem rescale {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) (y : ℝ) :
    ((n/d:ℕ):ℝ)*y/n = y/d := by
  have he : (d:ℝ)*((n/d:ℕ):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' h
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination y*he

theorem add_ok (hf : 0 < f.d) (hg : 0 < g.d) (x : ℝ) :
    (f.add g).value x = f.value x + g.value x := by
  have hp := Nat.lcm_pos hf hg
  simp only [value,add,join_ok,Int.cast_natCast,add_div,
    rescale hf hp (Nat.dvd_lcm_left _ _),rescale hg hp (Nat.dvd_lcm_right _ _)]

end Packed
end
end Leech24.Radial
