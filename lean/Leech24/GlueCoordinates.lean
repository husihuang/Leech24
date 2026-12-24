import Leech24.GlueIndices

/-!
# Integer coordinates for the four-dimensional glue and the orthogonal summands
-/
namespace Leech24.SwitchTest
noncomputable section
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix

abbrev Y := Fin 4 → ℤ
abbrev Z := Fin 3 → ℤ
abbrev Tail := Fin 17 → ℤ
abbrev Record := Y × Z × Tail

def totalY (y : Y) := ∑ j, y j

def normZ {n : ℕ} (y : Fin n → ℤ) := ∑ j, y j ^ 2

def shifted (e : Bool) (z : Z) := z 1 + if e then 0 else z 2

/-- Coordinates store twice the first block, the next three integers and
one third of the final coordinates. For the second lattice the third
integer in the middle block also belongs to the orthogonal summand. -/
def Compatible (e : Bool) (r : Record) :=
  (e = true → 3 ∣ r.2.1 2) ∧
  (∀ j, 2 ∣ r.1 j - shifted e r.2.1) ∧
  4 ∣ totalY r.1 - 2*(r.2.1 0 + r.2.1 1)

def baseQ (r : Record) := normZ r.1 + 4*normZ r.2.1 + 36*normZ r.2.2

def newQ (e : Bool) (r : Record) :=
  deformed e (normZ r.2.1) (totalY r.1) (normZ r.1) +
    (if e then 4*(r.2.1 2)^2 else 0) + 3600*normZ r.2.2

def Tiny (e : Bool) : Set Record :=
  {r | Compatible e r ∧ 0 < baseQ r ∧ baseQ r ≤ 16}

def Yblock (b : ℤ) (u : InnerKey) : Y :=
  ![adjusted b u.1,adjusted b u.2.1,adjusted b u.2.2.1,adjusted b u.2.2.2]

def Zblock (v : OuterKey) : Z := ![digit v.1,digit v.2.1,digit v.2.2]

def unpack (k : Addr) : Record := (Yblock (bTag k.1) k.2,Zblock k.1,0)

theorem normY_val (b : ℤ) (u : InnerKey) : normZ (Yblock b u) = ys b u := by
  simp [normZ,Yblock,Fin.sum_univ_succ,ys]
  ring

theorem normZ_val (v : OuterKey) : normZ (Zblock v) = zs v := by
  simp [normZ,Zblock,Fin.sum_univ_succ,zs]
  ring

theorem sumY_val (b : ℤ) (u : InnerKey) : totalY (Yblock b u) = yd b u := by
  simp [totalY,Yblock,Fin.sum_univ_succ,yd]
  ring

theorem base_val (k : Addr) : baseQ (unpack k) = ys (bTag k.1) k.2 + 4*zs k.1 := by
  simp only [baseQ,unpack,normY_val,normZ_val]
  simp [normZ]

theorem new_val {k : Addr} (h : baseTest e k.1) :
    newQ e (unpack k) = deformed e (zs k.1) (yd (bTag k.1) k.2) (ys (bTag k.1) k.2) := by
  simp only [newQ,unpack,normY_val,normZ_val,sumY_val]
  cases e
  · simp [normZ]
  simp [normZ,Zblock,h.2 rfl]

theorem normZ_nn {n : ℕ} (y : Fin n → ℤ) : 0 ≤ normZ y :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem one_sq {n : ℕ} (y : Fin n → ℤ) (i : Fin n) : (y i)^2 ≤ normZ y :=
  single_le_sum (f := fun j => (y j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem normZ_zero {n : ℕ} {y : Fin n → ℤ} (h : normZ y = 0) : y = 0 := by
  funext j
  exact sq_eq_zero_iff.mp (le_antisymm ((one_sq y j).trans_eq h) (sq_nonneg _))

end
end Leech24.SwitchTest
