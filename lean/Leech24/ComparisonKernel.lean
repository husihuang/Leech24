import Init

/-!
# Arithmetic for the two rows of Table B4

A profile records the multiplicities of the absolute values of the
centered numerators. At seven they are denoted by a,...,f, in increasing
order from 1 through 6. At three the four indices run from 0 through 3.
The two parity choices are 0 and 1. The return values 0,1,2 mean agreement,
an excluded input, and strict omission, respectively.
-/
namespace Leech24.Comparison

def cheap7 (_a b c d e f k : Nat) :=
  k + (k-f) + (k-(f+e)) + (k-(f+e+d)) + (k-(f+e+d+c)) + (k-(f+e+d+c+b))

def dear7 (a b c d e _f : Nat) :=
  8 + (1-a) + (1-(a+b)) + (1-(a+b+c)) + (1-(a+b+c+d)) + (1-(a+b+c+d+e))

def cheap3 (_a b c d : Nat) := (1-d) + (1-(d+c)) + (1-(d+c+b))

def label7 (q one three four extra t : Nat) :=
  if q + 28*t*one < 224 then 1
  else if q + 28*(if t = 0 then four else min extra three) ≤ 352 then 2
  else 0

def label3 (q one a t : Nat) :=
  if q + 12*t*one < 42 then 1
  else if q ≤ 28 ∧ 0 < a ∧ t = 1 then 2 else 0

def at7 (a b c d e f t : Nat) :=
  label7 (a+4*b+9*c+16*d+25*e+36*f)
    (cheap7 a b c d e f 1) (cheap7 a b c d e f 3) (cheap7 a b c d e f 4)
    (dear7 a b c d e f) t

def at3 (a b c d t : Nat) :=
  label3 (b+4*c+9*d) (cheap3 a b c d) a t

def accumulate (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => accumulate g k + g k

def upto (m : Nat) (g : Nat → Nat) := accumulate g (m+1)

def cases7 (w : Nat) (g : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) :=
  upto w fun a => upto (w-a) fun c =>
  upto (24-w) fun b => upto (24-w-b) fun d =>
    let f := 24-w-b-d
    let run := g a b c d (w-a-c) f
    if w = 0 then run ((b+f)%2) else run 0 + run 1

def cases3 (w : Nat) (g : Nat → Nat → Nat → Nat → Nat → Nat) :=
  upto (24-w) fun a => upto w fun b =>
    let c := 24-w-a
    let run := g a b c (w-b)
    if b+c = 0 then 0 else if w = 0 then run (c%2) else run 0 + run 1

def test7 (w : Nat) (g : Nat → Nat) :=
  cases7 w fun a b c d e f t => g (at7 a b c d e f t)

def test3 (w : Nat) (g : Nat → Nat) :=
  cases3 w fun a b c d t => g (at3 a b c d t)

def weights (g : Nat → Nat) := g 0 + upto 8 fun i => g (8+i*2)

def count7 (g : Nat → Nat) := 3 * weights fun w => test7 w g
def count3 (g : Nat → Nat) := weights fun w => test3 w g

def isShort (t : Nat) := if t = 1 then 1 else 0
def isMissing (t : Nat) := if t = 2 then 1 else 0
def allInputs (_ : Nat) := 1

end Leech24.Comparison
