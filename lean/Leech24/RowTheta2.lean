import Leech24.AuxiliaryRecipe
import Leech24.SplitChain
import Leech24.PairTheta2

namespace Leech24.Cert.Theta2
open Radial Auxiliary
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 26000

def formula : Recipe := ⟨2,(-3066120225209529/62500000000000000000),(-91264993571727/6250000000000000000000000000000),[((183/100),1)]⟩

def cuts0 : List ℚ := [(8/3)]

theorem part0_0 : single data 3648 (formula.exps (formula.z+formula.v)) ⟨true,formula.near,(8/3)⟩ = true := by decide +kernel

theorem test0 : rangeTest data 3648 (formula.exps (formula.z+formula.v)) formula.near formula.mid cuts0 = true := by
  rw [rangeTest,Bool.and_eq_true]
  exact ⟨by decide +kernel,
    cons_chain part0_0 (
    chain_nil (v := formula.mid) (by decide +kernel))⟩

def cuts1 : List ℚ := [(67/24),(271/96),(545/192),(137/48),(35/12),(19/6),(11/3),4]

theorem part1_0 : single data 3648 (formula.exps formula.z) ⟨true,formula.mid,(67/24)⟩ = true := by decide +kernel

theorem part1_1 : single data 3648 (formula.exps formula.z) ⟨true,(67/24),(271/96)⟩ = true := by decide +kernel

theorem part1_2 : single data 3648 (formula.exps formula.z) ⟨true,(271/96),(545/192)⟩ = true := by decide +kernel

theorem part1_3 : single data 3648 (formula.exps formula.z) ⟨true,(545/192),(137/48)⟩ = true := by decide +kernel

theorem part1_4 : single data 3648 (formula.exps formula.z) ⟨true,(137/48),(35/12)⟩ = true := by decide +kernel

theorem part1_5 : single data 3648 (formula.exps formula.z) ⟨true,(35/12),(19/6)⟩ = true := by decide +kernel

theorem part1_6 : single data 3648 (formula.exps formula.z) ⟨true,(19/6),(11/3)⟩ = true := by decide +kernel

theorem part1_7 : single data 3648 (formula.exps formula.z) ⟨true,(11/3),4⟩ = true := by decide +kernel

theorem test1 : rangeTest data 3648 (formula.exps formula.z) formula.mid formula.high cuts1 = true := by
  rw [rangeTest,Bool.and_eq_true]
  exact ⟨by decide +kernel,
    cons_chain part1_0 (
    cons_chain part1_1 (
    cons_chain part1_2 (
    cons_chain part1_3 (
    cons_chain part1_4 (
    cons_chain part1_5 (
    cons_chain part1_6 (
    cons_chain part1_7 (
    chain_nil (v := formula.high) (by decide +kernel)))))))))⟩

def cuts2 : List ℚ := [5,(11/2),(23/4),(93/16),(47/8),6,7,(15/2),(61/8),(123/16),(31/4),8,9,(19/2),10,11,(45/4),(91/8),(23/2),12,13,(53/4),(27/2),14,15,(31/2),16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38]

theorem part2_0 : single data 3648 (formula.exps 0) ⟨true,formula.high,5⟩ = true := by decide +kernel

theorem part2_1 : single data 3648 (formula.exps 0) ⟨true,5,(11/2)⟩ = true := by decide +kernel

theorem part2_2 : single data 3648 (formula.exps 0) ⟨true,(11/2),(23/4)⟩ = true := by decide +kernel

theorem part2_3 : single data 3648 (formula.exps 0) ⟨true,(23/4),(93/16)⟩ = true := by decide +kernel

theorem part2_4 : single data 3648 (formula.exps 0) ⟨true,(93/16),(47/8)⟩ = true := by decide +kernel

theorem part2_5 : single data 3648 (formula.exps 0) ⟨true,(47/8),6⟩ = true := by decide +kernel

theorem part2_6 : single data 3648 (formula.exps 0) ⟨true,6,7⟩ = true := by decide +kernel

theorem part2_7 : single data 3648 (formula.exps 0) ⟨true,7,(15/2)⟩ = true := by decide +kernel

theorem part2_8 : single data 3648 (formula.exps 0) ⟨true,(15/2),(61/8)⟩ = true := by decide +kernel

theorem part2_9 : single data 3648 (formula.exps 0) ⟨true,(61/8),(123/16)⟩ = true := by decide +kernel

theorem part2_10 : single data 3648 (formula.exps 0) ⟨true,(123/16),(31/4)⟩ = true := by decide +kernel

theorem part2_11 : single data 3648 (formula.exps 0) ⟨true,(31/4),8⟩ = true := by decide +kernel

theorem part2_12 : single data 3648 (formula.exps 0) ⟨true,8,9⟩ = true := by decide +kernel

theorem part2_13 : single data 3648 (formula.exps 0) ⟨true,9,(19/2)⟩ = true := by decide +kernel

theorem part2_14 : single data 3648 (formula.exps 0) ⟨true,(19/2),10⟩ = true := by decide +kernel

theorem part2_15 : single data 3648 (formula.exps 0) ⟨true,10,11⟩ = true := by decide +kernel

theorem part2_16 : single data 3648 (formula.exps 0) ⟨true,11,(45/4)⟩ = true := by decide +kernel

theorem part2_17 : single data 3648 (formula.exps 0) ⟨true,(45/4),(91/8)⟩ = true := by decide +kernel

theorem part2_18 : single data 3648 (formula.exps 0) ⟨true,(91/8),(23/2)⟩ = true := by decide +kernel

theorem part2_19 : single data 3648 (formula.exps 0) ⟨true,(23/2),12⟩ = true := by decide +kernel

theorem part2_20 : single data 3648 (formula.exps 0) ⟨true,12,13⟩ = true := by decide +kernel

theorem part2_21 : single data 3648 (formula.exps 0) ⟨true,13,(53/4)⟩ = true := by decide +kernel

theorem part2_22 : single data 3648 (formula.exps 0) ⟨true,(53/4),(27/2)⟩ = true := by decide +kernel

theorem part2_23 : single data 3648 (formula.exps 0) ⟨true,(27/2),14⟩ = true := by decide +kernel

theorem part2_24 : single data 3648 (formula.exps 0) ⟨true,14,15⟩ = true := by decide +kernel

theorem part2_25 : single data 3648 (formula.exps 0) ⟨true,15,(31/2)⟩ = true := by decide +kernel

theorem part2_26 : single data 3648 (formula.exps 0) ⟨true,(31/2),16⟩ = true := by decide +kernel

theorem part2_27 : single data 3648 (formula.exps 0) ⟨true,16,17⟩ = true := by decide +kernel

theorem part2_28 : single data 3648 (formula.exps 0) ⟨true,17,18⟩ = true := by decide +kernel

theorem part2_29 : single data 3648 (formula.exps 0) ⟨true,18,19⟩ = true := by decide +kernel

theorem part2_30 : single data 3648 (formula.exps 0) ⟨true,19,20⟩ = true := by decide +kernel

theorem part2_31 : single data 3648 (formula.exps 0) ⟨true,20,21⟩ = true := by decide +kernel

theorem part2_32 : single data 3648 (formula.exps 0) ⟨true,21,22⟩ = true := by decide +kernel

theorem part2_33 : single data 3648 (formula.exps 0) ⟨true,22,23⟩ = true := by decide +kernel

theorem part2_34 : single data 3648 (formula.exps 0) ⟨true,23,24⟩ = true := by decide +kernel

theorem part2_35 : single data 3648 (formula.exps 0) ⟨true,24,25⟩ = true := by decide +kernel

theorem part2_36 : single data 3648 (formula.exps 0) ⟨true,25,26⟩ = true := by decide +kernel

theorem part2_37 : single data 3648 (formula.exps 0) ⟨true,26,27⟩ = true := by decide +kernel

theorem part2_38 : single data 3648 (formula.exps 0) ⟨true,27,28⟩ = true := by decide +kernel

theorem part2_39 : single data 3648 (formula.exps 0) ⟨true,28,29⟩ = true := by decide +kernel

theorem part2_40 : single data 3648 (formula.exps 0) ⟨true,29,30⟩ = true := by decide +kernel

theorem part2_41 : single data 3648 (formula.exps 0) ⟨true,30,31⟩ = true := by decide +kernel

theorem part2_42 : single data 3648 (formula.exps 0) ⟨true,31,32⟩ = true := by decide +kernel

theorem part2_43 : single data 3648 (formula.exps 0) ⟨true,32,33⟩ = true := by decide +kernel

theorem part2_44 : single data 3648 (formula.exps 0) ⟨true,33,34⟩ = true := by decide +kernel

theorem part2_45 : single data 3648 (formula.exps 0) ⟨true,34,35⟩ = true := by decide +kernel

theorem part2_46 : single data 3648 (formula.exps 0) ⟨true,35,36⟩ = true := by decide +kernel

theorem part2_47 : single data 3648 (formula.exps 0) ⟨true,36,37⟩ = true := by decide +kernel

theorem part2_48 : single data 3648 (formula.exps 0) ⟨true,37,38⟩ = true := by decide +kernel

theorem test2 : rangeTest data 3648 (formula.exps 0) formula.high 38 cuts2 = true := by
  rw [rangeTest,Bool.and_eq_true]
  exact ⟨by decide +kernel,
    cons_chain part2_0 (
    cons_chain part2_1 (
    cons_chain part2_2 (
    cons_chain part2_3 (
    cons_chain part2_4 (
    cons_chain part2_5 (
    cons_chain part2_6 (
    cons_chain part2_7 (
    cons_chain part2_8 (
    cons_chain part2_9 (
    cons_chain part2_10 (
    cons_chain part2_11 (
    cons_chain part2_12 (
    cons_chain part2_13 (
    cons_chain part2_14 (
    cons_chain part2_15 (
    cons_chain part2_16 (
    cons_chain part2_17 (
    cons_chain part2_18 (
    cons_chain part2_19 (
    cons_chain part2_20 (
    cons_chain part2_21 (
    cons_chain part2_22 (
    cons_chain part2_23 (
    cons_chain part2_24 (
    cons_chain part2_25 (
    cons_chain part2_26 (
    cons_chain part2_27 (
    cons_chain part2_28 (
    cons_chain part2_29 (
    cons_chain part2_30 (
    cons_chain part2_31 (
    cons_chain part2_32 (
    cons_chain part2_33 (
    cons_chain part2_34 (
    cons_chain part2_35 (
    cons_chain part2_36 (
    cons_chain part2_37 (
    cons_chain part2_38 (
    cons_chain part2_39 (
    cons_chain part2_40 (
    cons_chain part2_41 (
    cons_chain part2_42 (
    cons_chain part2_43 (
    cons_chain part2_44 (
    cons_chain part2_45 (
    cons_chain part2_46 (
    cons_chain part2_47 (
    cons_chain part2_48 (
    chain_nil (v := 38) (by decide +kernel))))))))))))))))))))))))))))))))))))))))))))))))))⟩

theorem regions : formula.Verified data :=
  Recipe.of_tests valid (by decide +kernel) test0 test1 test2

end
end Leech24.Cert.Theta2
