import Leech24.ShellCoordinate
import Leech24.WordPacking

/-!
# Unique decoding of all sites in a distance window
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

abbrev Label := Fin 2 × Fin 4096
abbrev Input := Label × Choice
def flag (l : Label) : ℤ := l.1.val
def codeword (l : Label) := gen (information l.2)
def vector (n : ℕ) (C : ZVec) (l : Label) := raw n C (flag l) (codeword l)
def shifts (n : ℕ) (C : ZVec) (u : Input) := translate n (vector n C u.1) u.2
def point (n : ℕ) (C : ZVec) (u : Input) :=
  leechPoint (flag u.1) (codeword u.1) (shifts n C u)

theorem flag_cases (l : Label) : flag l = 0 ∨ flag l = 1 := by
  unfold flag
  omega

theorem num_injective {d : Word} {z w : ZVec} {a : ℤ}
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (he : leechPoint a c z = leechPoint b d w) :
    a=b ∧ c=d ∧ z=w := by
  have hm := iv_injective (smul_right_injective Space (by positivity : (Real.sqrt 8)⁻¹ ≠ 0) he)
  have hh (i : Ax) := congrFun hm i
  simp only [leechNum_at] at hh
  have hab : a = b := by have := hh 0; omega
  have hcd : c = d := by
    apply bits_injective
    funext i
    have h1 := hh i
    have h2 := bits_cases c i
    have h3 := bits_cases d i
    omega
  subst d
  exact ⟨hab,rfl,funext fun i => by have := hh i; omega⟩

theorem point_injective (n : ℕ) (C : ZVec) : Function.Injective (point n C) := by
  rintro ⟨l,p⟩ ⟨m,t⟩ he
  obtain ⟨hf,hc,hs⟩ := num_injective (flag_cases l) (flag_cases m) he
  have h : l = m :=
    Prod.ext (Fin.ext (by unfold flag at hf; exact_mod_cast hf : l.1.val = m.1.val))
      (information_injective (gen_inj hc))
  subst m
  exact congrArg (Prod.mk l) (shift_unique n (vector n C l) hs)

theorem code_address (hx : x ∈ Standard.Λ) :
    ∃ l : Label, ∃ z, 2 ∣ tot z - flag l ∧ x = leechPoint (flag l) (codeword l) z := by
  change x ∈ (Standard.Λ : Set Space) at hx
  rw [standard_set,polynomial_eq] at hx
  obtain ⟨c,b,z,⟨v,rfl⟩,hb,hs,hx⟩ := hx
  obtain ⟨t,rfl⟩ := all_information.surjective v
  rcases hb with rfl|rfl
  · exact ⟨(0,t),z,hs,hx⟩
  exact ⟨(1,t),z,hs,hx⟩

def sphere (n : ℕ) (C : ZVec) (k : ℕ) : Set Space :=
  {x | x ∈ Standard.Λ ∧ q (x - ctr n C) = sqRadius n k}

def Test (n : ℕ) (C : ZVec) (k : ℕ) (u : Input) : Prop :=
  2 ∣ tot (shifts n C u) - flag u.1 ∧
    value n (vector n C u.1) (shifts n C u) = 16*(n:ℤ)*(n+k)

theorem addresses [NeZero n] (C : ZVec) (hk : k ≤ n) :
    Set.BijOn (point n C) {u | Test n C k u} (sphere n C k) := by
  refine ⟨?_,(point_injective n C).injOn,?_⟩
  · intro u hu
    refine ⟨?_,(radius_iff C _ _ _ k).mpr hu.2⟩
    change point n C u ∈ (Standard.Λ : Set Space)
    rw [standard_set,polynomial_eq]
    exact ⟨_,_,_,⟨_,rfl⟩,flag_cases u.1,hu.1,rfl⟩
  · rintro x ⟨hx,he⟩
    obtain ⟨l,z,hz,rfl⟩ := code_address hx
    rw [radius_iff] at he
    obtain ⟨p,hp⟩ := shift_complete (NeZero.pos n) (vector n C l) z hk he
    subst z
    exact ⟨(l,p),⟨hz,he⟩,rfl⟩

end
end Leech24.Counting
