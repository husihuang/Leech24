import Init

/-!
# The arithmetic of the short-shell checks

This small source has no dependency on the geometric library. The link to
the lattice and the target spheres is proved in the Counting namespace.
-/
namespace Leech24.Counting.Fast

def vector7 : Nat → Int
  | 0 => 32
  | 1 => -8
  | 2 => 8
  | 3 => -4
  | 4 => -4
  | 5 => -4
  | 6 => -12
  | 7 => -12
  | 8 => 0
  | 9 => -8
  | 10 => 12
  | 11 => -12
  | 12 => -8
  | 13 => 12
  | 14 => -12
  | 15 => -12
  | 16 => 12
  | 17 => 4
  | 18 => -4
  | 19 => -4
  | 20 => 8
  | 21 => -8
  | 22 => -4
  | 23 => -4
  | _ => 0

def vector9 : Nat → Int
  | 0 => 12
  | 1 => -4
  | 2 => 8
  | 3 => 12
  | 4 => -4
  | 5 => -16
  | 6 => -8
  | 7 => 4
  | 8 => -12
  | 9 => -16
  | 10 => 0
  | 11 => 12
  | 12 => -12
  | 13 => -16
  | 14 => 4
  | 15 => 16
  | 16 => -16
  | 17 => 16
  | 18 => -12
  | 19 => 0
  | 20 => 16
  | 21 => 4
  | 22 => -4
  | 23 => 0
  | _ => 0

def vector25 : Nat → Int
  | 0 => 0
  | 1 => 32
  | 2 => 52
  | 3 => 20
  | 4 => 32
  | 5 => 0
  | 6 => -48
  | 7 => 0
  | 8 => -44
  | 9 => -48
  | 10 => -48
  | 11 => 0
  | 12 => 0
  | 13 => 20
  | 14 => 12
  | 15 => 44
  | 16 => 48
  | 17 => 24
  | 18 => 40
  | 19 => 8
  | 20 => 8
  | 21 => -48
  | 22 => -48
  | 23 => -48
  | _ => 0

def axis (n : Nat) := if n = 7 then vector7 else if n = 9 then vector9 else vector25

def row : Nat → Nat
  | 0 => 11415553
  | 1 => 14442498
  | 2 => 1503236
  | 3 => 3006472
  | 4 => 6012944
  | 5 => 10072096
  | 6 => 11755584
  | 7 => 15122560
  | 8 => 6533376
  | 9 => 15290880
  | 10 => 8164352
  | 11 => 14096384
  | _ => 0

def word (t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => word t j ^^^ (if t.testBit j then row j else 0)

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sumN f i + f i

def prodZ (f : Nat → Int) : Nat → Int
  | 0 => 1
  | i+1 => prodZ f i * f i

def selectNat (x : Nat) (f : Nat → Bool → Nat) (i : Nat) :=
  if x.testBit i then f i true else f i false

def selectInt (x : Nat) (f : Nat → Bool → Int) (i : Nat) :=
  if x.testBit i then f i true else f i false

def residue (n : Nat) (b : Int) (i : Nat) (v : Bool) :=
  (n : Int) * (2*(if v then 1 else 0) + b) - axis n i

def rem (n : Nat) (r : Int) := (r + 2*n) % (4*(n:Int)) - 2*n

def sqB (n : Nat) (b : Int) (i : Nat) (v : Bool) :=
  ((rem n (residue n b i v)) ^ 2).toNat

def power (d : Nat) := 1 <<< (56*d)
def mon (D d : Nat) : Int := if d ≤ D then power d else 0
def sign (z : Int) : Int := if z % 2 = 0 then 1 else -1

def posB (n D : Nat) (b : Int) (i : Nat) (v : Bool) : Int :=
  let r := rem n (residue n b i v)
  1 + mon D (2*(n:Int)+r).toNat + mon D (2*(n:Int)-r).toNat

def negB (n D : Nat) (b : Int) (i : Nat) (v : Bool) : Int :=
  let q := residue n b i v
  let r := rem n q
  sign (-((q + 2*n)/(4*(n:Int)))) *
    (1 - mon D (2*(n:Int)+r).toNat - mon D (2*(n:Int)-r).toNat)

def floorB (n : Nat) (b : Int) (x : Nat) := sumN (selectNat x (sqB n b)) 24
def unsignedB (n D : Nat) (b : Int) (x : Nat) := prodZ (selectInt x (posB n D b)) 24
def signedB (n D : Nat) (b : Int) (x : Nat) := prodZ (selectInt x (negB n D b)) 24

def entry (n : Nat) (b : Int) (x : Nat) :=
  let y := floorB n b x
  let j := y / (8*n)
  let D := 2*(n+7)-j
  if y % (8*n) = 0 ∧ j ≤ 2*(n+7) then
    power j * ((unsignedB n D b x + sign b * signedB n D b x).toNat / 2)
  else 0

def atWord (n t : Nat) :=
  entry n 0 (word t 12) + entry n 1 (word t 12)

def block (n a len : Nat) := sumN (fun t => atWord n (a+t)) len

def bound (n : Nat) := power (2*(n+7)+1)

def encode (n a b c d e f g h : Nat) :=
  a*power (2*(n+0)) + b*power (2*(n+1)) + c*power (2*(n+2)) + d*power (2*(n+3)) +
  e*power (2*(n+4)) + f*power (2*(n+5)) + g*power (2*(n+6)) + h*power (2*(n+7))

def Valid (n a len z : Nat) := block n a len % bound n = z

instance (n a len z : Nat) : Decidable (Valid n a len z) := by unfold Valid; infer_instance

end Leech24.Counting.Fast
