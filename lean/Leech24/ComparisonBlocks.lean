import Leech24.BlockRotation
import Leech24.ChangeMagnitudes

/-!
# Block counts and their interpretation on every partition of the coordinates
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

/-- In the input order each consecutive pair counts unmarked and marked
positions in one block. In the magnitude order the six positions stand
for absolute values 1 through 6, in increasing order. -/
structure Six where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Six.total (x : Six) := x.a+x.b+x.c+x.d+x.e+x.f
def Six.odd (x : Six) := x.a+x.c+x.e
def Six.marked (x : Six) := x.b+x.d+x.f
def Four.total (x : Four) := x.a+x.b+x.c+x.d
def Four.odd (x : Four) := x.b+x.d

def raw (n x : Trip) : Six :=
  ⟨n.1-x.1,x.1,n.2.1-x.2.1,x.2.1,n.2.2-x.2.2,x.2.2⟩

def Six.sizes (x : Six) : Trip := (x.a+x.b,x.c+x.d,x.e+x.f)
def Six.ones (x : Six) : Trip := (x.b,x.d,x.f)

theorem raw_inverse (x : Six) : raw x.sizes x.ones = x := by
  simp [raw,Six.sizes,Six.ones]

theorem raw_image (n x : Trip) (h₁ : x.1 ≤ n.1) (h₂ : x.2.1 ≤ n.2.1)
    (h₃ : x.2.2 ≤ n.2.2) :
    (raw n x).sizes = n ∧ (raw n x).ones = x := by
  simp [raw,Six.sizes,Six.ones,Nat.sub_add_cancel h₁,Nat.sub_add_cancel h₂,
    Nat.sub_add_cancel h₃]

def input7 (k : Fin 3) (x : Six) : Six :=
  if k = 0 then ⟨x.b,x.e,x.d,x.c,x.f,x.a⟩
  else if k = 1 then ⟨x.d,x.c,x.f,x.a,x.b,x.e⟩
  else ⟨x.f,x.a,x.b,x.e,x.d,x.c⟩

def sort7 (k : Fin 3) (x : Six) : Six :=
  if k = 0 then ⟨x.f,x.a,x.d,x.c,x.b,x.e⟩
  else if k = 1 then ⟨x.d,x.e,x.b,x.a,x.f,x.c⟩
  else ⟨x.b,x.c,x.f,x.e,x.d,x.a⟩

def reorder (k : Fin 3) : Six ≃ Six where
  toFun := input7 k
  invFun := sort7 k
  left_inv := by intro x;fin_cases k <;> rfl
  right_inv := by intro x;fin_cases k <;> rfl

theorem preserved7 (k : Fin 3) (x : Six) :
    (input7 k x).total = x.total ∧ (input7 k x).marked = x.odd := by
  unfold input7
  split_ifs <;> simp only [Six.total,Six.marked,Six.odd] <;> omega

def input3 (x : Four) : Six := ⟨x.a,x.d,x.c,x.b,0,0⟩
def sort3 (r : Six) : Four := ⟨r.a,r.d,r.c,r.b⟩

theorem preserved3 (x : Four) :
    sort3 (input3 x) = x ∧ (input3 x).total = x.total ∧ (input3 x).marked = x.odd ∧
    (input3 x).sizes.2.1 = x.c+x.b := by
  refine ⟨rfl,?_,?_,rfl⟩ <;>
    simp only [input3,Four.total,Six.total,Six.marked,Four.odd] <;> omega

theorem inverse3 (x : Six) (he : x.e = 0) (hf : x.f = 0) : input3 (sort3 x) = x := by
  cases x
  simp_all [input3,sort3]

def partValue (p k j : ℤ) (a b : ℕ) (g : ℤ → ℤ) :=
  (a:ℤ)*g (center p (2*k*j)) + (b:ℤ)*g (center p (2*k*j+p))

def marks (p k : ℤ) (r : Six) (g : ℤ → ℤ) :=
  partValue p k (shiftLabel p) r.a r.b g +
  partValue p k (shiftLabel p+1) r.c r.d g +
  partValue p k (shiftLabel p+2) r.e r.f g

def Realized (p k : ℤ) (r : Six) (B : ZVec) :=
  ∀ g : ℤ → ℤ, ∑ i, g (B i) = marks p k r g

theorem realize (D : Parts) (w : Word) (p k : ℤ) :
    Realized p k (raw D.sizes (D.weights w)) (baseVec p k (D.labels p) w) := by
  intro g
  have one (S : Finset Ax) (j : ℤ) (hj : ∀ i ∈ S, D.labels p i = j) :
      ∑ i ∈ S, g (baseVec p k (D.labels p) w i) =
        partValue p k j (S.card-width w S) (width w S) g := by
    let H := fun i => g (baseVec p k (D.labels p) w i)
    have h₀ (i) (hi : i ∈ S) (h : bits w i = 0) :
        H i = g (center p (2*k*j)) := by simp [H,baseVec,residue,hj i hi,h]
    have h₁ (i) (hi : i ∈ S) (h : bits w i = 1) :
        H i = g (center p (2*k*j+p)) := by simp [H,baseVec,residue,hj i hi,h]
    simpa only [H,nsmul_eq_mul,partValue] using block_sum S w H _ _ h₀ h₁
  have ha (i) (hi : i ∈ D.A) : D.labels p i = shiftLabel p := if_pos hi
  have hb (i) (hi : i ∈ D.B) : D.labels p i = shiftLabel p+1 := by
    simp only [Parts.labels,if_neg (disjoint_right.mp D.ab hi),if_pos hi]
  have hc (i) (hi : i ∈ D.C) : D.labels p i = shiftLabel p+2 := by
    have hh := disjoint_right.mp D.abc hi
    rw [mem_union,not_or] at hh
    simp only [Parts.labels,if_neg hh.1,if_neg hh.2]
  rw [← D.all,sum_union D.abc,sum_union D.ab,one _ _ ha,one _ _ hb,one _ _ hc]
  rfl

end
end Leech24.Comparison
