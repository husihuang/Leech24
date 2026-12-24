import Init

/-!
# A finite arithmetic test for the two lattices of H.5
-/
namespace Leech24.SwitchTest

/-- False is the first example. True is the second example. -/
abbrev Key := Fin 5
abbrev InnerKey := Key × Key × Key × Key
abbrev OuterKey := Key × Key × Key

def digit (a : Key) := (a.val:Int)-2
def adjusted (b : Int) (a : Key) := 2*digit a+b

def smallSum (f : Key → Nat) := f 0 + f 1 + f 2 + f 3 + f 4

def sumY (f : InnerKey → Nat) :=
  smallSum fun i => smallSum fun j => smallSum fun k => smallSum fun l => f (i,j,k,l)

def sumZ (f : OuterKey → Nat) :=
  smallSum fun i => smallSum fun j => smallSum fun k => f (i,j,k)

def yd (b : Int) (u : InnerKey) :=
  adjusted b u.1 + adjusted b u.2.1 + adjusted b u.2.2.1 + adjusted b u.2.2.2

def ys (b : Int) (u : InnerKey) :=
  (adjusted b u.1)^2 + (adjusted b u.2.1)^2 + (adjusted b u.2.2.1)^2 + (adjusted b u.2.2.2)^2

def zs (v : OuterKey) := (digit v.1)^2 + (digit v.2.1)^2 + (digit v.2.2)^2

def aTag (v : OuterKey) := (digit v.1 + digit v.2.1)%2
def bTag (v : OuterKey) := (digit v.2.1 + digit v.2.2)%2

def baseTest (e : Bool) (v : OuterKey) := zs v ≤ 4 ∧ (e = true → digit v.2.2 = 0)
instance (e : Bool) (v : OuterKey) : Decidable (baseTest e v) := by unfold baseTest; infer_instance

def eligible (r a b : Int) (u : InnerKey) :=
  4 ∣ yd b u - 2*a ∧ 0 < ys b u + 4*r ∧ ys b u + 4*r ≤ 16
instance (r a b : Int) (u : InnerKey) : Decidable (eligible r a b u) := by
  unfold eligible; infer_instance

def deformed (e : Bool) (r a s : Int) :=
  if e then 102*s-a^2+396*r else 102*s+392*r

def safe (m : Int) := 800 ≤ m ∧ (m ≤ 1584 ∨ 1616 ≤ m)
instance (m : Int) : Decidable (safe m) := by unfold safe; infer_instance

/-- A failed test contributes more than the total count in either example. -/
def charge (e : Bool) (r a b : Int) (u : InnerKey) :=
  if eligible r a b u then
    if safe (deformed e r (yd b u) (ys b u)) then 1 else 1000
  else 0

def row (r : Int) : Nat := if r = 0 then 48 else if r = 1 then 40 else if r = 2 then 8 else 1
def wanted (e : Bool) : Nat := if e then 244 else 398

def total (e : Bool) :=
  sumZ fun v => if baseTest e v then row (zs v) else 0

end Leech24.SwitchTest
