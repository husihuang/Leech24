import Leech24.OddTaylor

/-!
# Homogeneous evaluation of the Taylor lower bound
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

def taylor : Packed :=
  ⟨[8841761993739701954543616000000,
    8841761993739701954543616000000,
    4420880996869850977271808000000,
    1473626998956616992423936000000,
    368406749739154248105984000000,
    73681349947830849621196800000,
    12280224991305141603532800000,
    1754317855900734514790400000,
    219289731987591814348800000,
    24365525776399090483200000,
    2436552577639909048320000,
    221504779785446277120000,
    18458731648787189760000,
    1419902434522091520000,
    101421602465863680000,
    6761440164390912000,
    422590010274432000,
    24858235898496000,
    1381013105472000,
    72684900288000,
    3634245014400,
    173059286400,
    7866331200,
    342014400,
    14250600,
    570024,
    21924,
    812,
    29,
    1],8841761993739701954543616000000⟩

set_option maxHeartbeats 2400000 in
theorem packed_value (x : ℝ) : taylor.value x = sectionExp 30 x := by
  norm_num [sectionExp,Finset.sum_range_succ,Nat.factorial,taylor,Packed.value,Code.series]
  ring

theorem taylor_lower (x : ℝ) : taylor.value x ≤ exp x := by
  rw [packed_value]
  exact taylor29 x

@[fun_prop] theorem continuous_taylor : Continuous taylor.value := by
  rw [show taylor.value = sectionExp 30 from funext packed_value]
  unfold sectionExp
  fun_prop

end
end Leech24.QuadraticFit
