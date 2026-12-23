import Leech24.CountDefinitions

/-!
# Integer rows for the order-three and order-seven comparisons
-/
namespace Leech24.Frame
noncomputable section
def certCutoff (p : ℤ) : ℕ := if p = 3 then 64 else 352

structure Scheme where
  p : ℤ
  n : Trip
  t : ℕ

abbrev Kind := Trip × ℕ
def origin : Kind := ((0,0,0),0)

def amount (S : Scheme) (x : Kind) (k : ℤ) (s : ℕ) :=
  (grouped S.p k S.n x.1).count S.p x.2 s

def admissibleRow (p k : ℤ) (s : ℕ) : Bool := decide (1 ≤ k ∧ 2*k < p ∧ s ≤ certCutoff p)

inductive Rate where
  | cap (k : ℤ) (s : ℕ)
  | split (j : Trip)
  | whole (j : ℕ)
  | inside (u v j : ℕ)
  | bal (a : ℤ)

def Rate.valid (p : ℤ) : Rate → Bool
  | .cap k s => admissibleRow p k s
  | _ => true

def Rate.tariff (S : Scheme) (x : Kind) : Rate → ℤ
  | .cap k s => amount S x k s
  | .split j => -(kr S.n.1 x.1.1 j.1 * kr S.n.2.1 x.1.2.1 j.2.1 * kr S.n.2.2 x.1.2.2 j.2.2)
  | .whole j => -kr 24 (size3 x.1) j
  | .inside u v j => if S.t = 0 then 0 else -(tagSign u v x.2 (size3 x.1) * kr S.t (size3 x.1) j)
  | .bal a => if S.t = 0 then 0 else a*(2*(size3 x.1:ℤ)-S.t)

def Rate.ceiling (p : ℤ) : Rate → ℤ
  | .cap _ s => layerLimit p s
  | _ => 0

abbrev Rates := List (ℕ × Rate)

def tariff (S : Scheme) (x : Kind) : Rates → ℤ
  | [] => 0
  | (a,r)::rs => (a:ℤ) * r.tariff S x + tariff S x rs

def ceilingCost (p : ℤ) : Rates → ℤ
  | [] => 0
  | (a,r)::rs => (a:ℤ) * r.ceiling p + ceilingCost p rs

def validRates (p : ℤ) : Rates → Bool
  | [] => true
  | (_,r)::rs => r.valid p && validRates p rs

def Scheme.lengths (S : Scheme) : Trip :=
  if S.t = 0 then S.n else (0,S.t,0)

def bitsWithin (x b : Trip) : Prop := x.1 ≤ b.1 ∧ x.2.1 ≤ b.2.1 ∧ x.2.2 ≤ b.2.2

def nontrivialKind (S : Scheme) (x : Kind) : Prop :=
  bitsWithin x.1 S.lengths ∧ x.2 ≤ 1 ∧ 8 ≤ size3 x.1 ∧ 2 ∣ size3 x.1

def forbidden (S : Scheme) (x : Kind) (j : ℕ) : Bool :=
  let k := ((j / 512:ℕ):ℤ)
  let s := j % 512
  admissibleRow S.p k s && decide ((layerLimit S.p s:ℤ) <
    amount S origin k s + amount S x k s)

def zeroFail (S : Scheme) (k : ℤ) (s : ℕ) : Bool :=
  admissibleRow S.p k s && decide ((layerLimit S.p s:ℤ) < amount S origin k s)

def location (b : Trip) (x : Kind) :=
  2 * ((x.1.1 * (b.2.1+1) + x.1.2.1) * (b.2.2+1) + x.1.2.2) + x.2

def getHint (h i : ℕ) : ℕ := (h >>> (11*i)) % 2048

def checkKind (S : Scheme) (rs : Rates) (r h : ℕ) (x : Kind) : Bool :=
  let j := getHint h (location S.lengths x)
  if j = 0 then decide ((r:ℤ) ≤ tariff S x rs) else forbidden S x j

def upTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | i+1 => f (i+1) && upTo f i

def checkAll (S : Scheme) (rs : Rates) (r h : ℕ) : Bool :=
  let b := S.lengths
  upTo (fun i => upTo (fun j => upTo (fun k =>
    let x := (i,j,k)
    if 8 ≤ size3 x ∧ 2 ∣ size3 x then
      checkKind S rs r h (x,0) && checkKind S rs r h (x,1)
    else true) b.2.2) b.2.1) b.1

def certify (S : Scheme) (B : ℕ) (rs : Rates) (r h : ℕ) : Bool :=
  validRates S.p rs &&
    decide (ceilingCost S.p rs < tariff S origin rs + ((B:ℤ)-1)*(r:ℤ)) &&
    checkAll S rs r h

inductive Excluded (S : Scheme) (B : ℕ) : Prop
  | byZero (k : ℤ) (s : ℕ) (test : zeroFail S k s = true)
  | byRows (rs : Rates) (r h : ℕ) (test : certify S B rs r h = true)

end
end Leech24.Frame
