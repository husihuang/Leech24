import Leech24.ComparisonKernel

/-!
# Counting the order-seven profiles on which the sign matters

Each summand is indexed by a profile of the centered absolute values
of the rotated data. The three terms refer to the new multipliers
one, two and three. No sign is specified at this stage.
-/
namespace Leech24.Comparison

def alteration (a b c d e f : Nat) :=
  if a+4*b+9*c+16*d+25*e+36*f ≤ 352 then
    (e+a)%2 + (c+e)%2 + (a+c)%2
  else 0

def byWeight (w : Nat) :=
  upto w fun a => upto (w-a) fun c =>
  upto (24-w) fun b => upto (24-w-b) fun d =>
    alteration a b c d (w-a-c) (24-w-b-d)

end Leech24.Comparison
