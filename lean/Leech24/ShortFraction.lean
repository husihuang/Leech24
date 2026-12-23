import Leech24.ShortIndicator

/-!
# The two constants for j at most 16 and j equal to 18
-/
namespace Leech24.Short
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A] [Binary G]
variable {U V : AddSubgroup G}
variable {x y z t u v a b : G} {r s w h k : A}

namespace Model
variable (m : Model A G)
variable [Fintype G]

def alpha (j : ℕ) : ℝ := if j = 18 then 641/1000 else 63/100
def cap (j : ℕ) := alpha j * 2^(25-j)

theorem fraction {j : ℕ} (hj : j ≤ 18) (he : j%2 = 0)
    (hc : Nat.card G = 2^(24-j)) : (size m.S : ℝ) ≤ alpha j * 2^(24-j) := by
  rw [Nat.card_eq_fintype_card] at hc
  have ht := m.count
  rw [hc] at ht
  unfold alpha
  split
  · subst j
    norm_num at ht ⊢
    have hs : size m.S ≤ 41 := by omega
    linarith only [show (size m.S:ℝ) ≤ 41 by exact_mod_cast hs]
  · have hn : 8 ≤ 24-j := by omega
    have hm : 256 ≤ 2^(24-j) := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) hn
    have hs : 100*size m.S ≤ 63*2^(24-j) := by omega
    have hr : 100*(size m.S:ℝ) ≤ 63*(2:ℝ)^(24-j) := by exact_mod_cast hs
    linarith only [hr]

theorem estimate {j : ℕ} (hj : j ≤ 18) (he : j%2 = 0) (hc : Nat.card G = 2^(24-j)) :
    2*(size m.S:ℝ) ≤ cap j := by
  rw [cap,show 25-j = 24-j+1 by omega,pow_succ]
  linarith only [m.fraction hj he hc]

end Model

end
end Leech24.Short
