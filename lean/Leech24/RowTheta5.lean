import Leech24.AuxiliaryRecipe
import Leech24.SplitChain
import Leech24.PairTheta5

namespace Leech24.Cert.Theta5
open Radial Auxiliary
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 26000

def formula : Recipe := ⟨(5/2),(-6579841853078147/5000000000000000000),(-6550755132795231/1000000000000000000),[((127/100),1)]⟩

def cuts0 : List ℚ := [(32/15)]

theorem part0_0 : single data 3648 (formula.exps (formula.z+formula.v)) ⟨true,formula.near,(32/15)⟩ = true := by decide +kernel

theorem test0 : rangeTest data 3648 (formula.exps (formula.z+formula.v)) formula.near formula.mid cuts0 = true := by
  rw [rangeTest,Bool.and_eq_true]
  exact ⟨by decide +kernel,
    cons_chain part0_0 (
    chain_nil (v := formula.mid) (by decide +kernel))⟩

def cuts1 : List ℚ := [(47/15),(16/5)]

theorem part1_0 : single data 3648 (formula.exps formula.z) ⟨true,formula.mid,(47/15)⟩ = true := by decide +kernel

theorem part1_1 : single data 3648 (formula.exps formula.z) ⟨true,(47/15),(16/5)⟩ = true := by decide +kernel

theorem test1 : rangeTest data 3648 (formula.exps formula.z) formula.mid formula.high cuts1 = true := by
  rw [rangeTest,Bool.and_eq_true]
  exact ⟨by decide +kernel,
    cons_chain part1_0 (
    cons_chain part1_1 (
    chain_nil (v := formula.high) (by decide +kernel)))⟩

def cuts2 : List ℚ := [(21/5),(26/5),(57/10),(119/20),(243/40),(491/80),(987/160),(31/5),(36/5),(41/5),(333/40),(169/20),(87/10),(46/5),(51/5),(107/10),(433/40),(219/20),(56/5),(61/5),(127/10),(259/20),(66/5),(71/5),(76/5),(157/10),(81/5),(86/5),(91/5),(96/5),(101/5),(106/5),(111/5),(116/5),(121/5),(126/5),(131/5),(136/5),(141/5),(146/5),(151/5),(156/5),(161/5),(166/5),(171/5),(176/5),(181/5),(186/5),38]

theorem part2_0 : single data 3648 (formula.exps 0) ⟨true,formula.high,(21/5)⟩ = true := by decide +kernel

theorem part2_1 : single data 3648 (formula.exps 0) ⟨true,(21/5),(26/5)⟩ = true := by decide +kernel

theorem part2_2 : single data 3648 (formula.exps 0) ⟨true,(26/5),(57/10)⟩ = true := by decide +kernel

theorem part2_3 : single data 3648 (formula.exps 0) ⟨true,(57/10),(119/20)⟩ = true := by decide +kernel

theorem part2_4 : single data 3648 (formula.exps 0) ⟨true,(119/20),(243/40)⟩ = true := by decide +kernel

theorem part2_5 : single data 3648 (formula.exps 0) ⟨true,(243/40),(491/80)⟩ = true := by decide +kernel

theorem part2_6 : single data 3648 (formula.exps 0) ⟨true,(491/80),(987/160)⟩ = true := by decide +kernel

theorem part2_7 : single data 3648 (formula.exps 0) ⟨true,(987/160),(31/5)⟩ = true := by decide +kernel

theorem part2_8 : single data 3648 (formula.exps 0) ⟨true,(31/5),(36/5)⟩ = true := by decide +kernel

theorem part2_9 : single data 3648 (formula.exps 0) ⟨true,(36/5),(41/5)⟩ = true := by decide +kernel

theorem part2_10 : single data 3648 (formula.exps 0) ⟨true,(41/5),(333/40)⟩ = true := by decide +kernel

theorem part2_11 : single data 3648 (formula.exps 0) ⟨true,(333/40),(169/20)⟩ = true := by decide +kernel

theorem part2_12 : single data 3648 (formula.exps 0) ⟨true,(169/20),(87/10)⟩ = true := by decide +kernel

theorem part2_13 : single data 3648 (formula.exps 0) ⟨true,(87/10),(46/5)⟩ = true := by decide +kernel

theorem part2_14 : single data 3648 (formula.exps 0) ⟨true,(46/5),(51/5)⟩ = true := by decide +kernel

theorem part2_15 : single data 3648 (formula.exps 0) ⟨true,(51/5),(107/10)⟩ = true := by decide +kernel

theorem part2_16 : single data 3648 (formula.exps 0) ⟨true,(107/10),(433/40)⟩ = true := by decide +kernel

theorem part2_17 : single data 3648 (formula.exps 0) ⟨true,(433/40),(219/20)⟩ = true := by decide +kernel

theorem part2_18 : single data 3648 (formula.exps 0) ⟨true,(219/20),(56/5)⟩ = true := by decide +kernel

theorem part2_19 : single data 3648 (formula.exps 0) ⟨true,(56/5),(61/5)⟩ = true := by decide +kernel

theorem part2_20 : single data 3648 (formula.exps 0) ⟨true,(61/5),(127/10)⟩ = true := by decide +kernel

theorem part2_21 : single data 3648 (formula.exps 0) ⟨true,(127/10),(259/20)⟩ = true := by decide +kernel

theorem part2_22 : single data 3648 (formula.exps 0) ⟨true,(259/20),(66/5)⟩ = true := by decide +kernel

theorem part2_23 : single data 3648 (formula.exps 0) ⟨true,(66/5),(71/5)⟩ = true := by decide +kernel

theorem part2_24 : single data 3648 (formula.exps 0) ⟨true,(71/5),(76/5)⟩ = true := by decide +kernel

theorem part2_25 : single data 3648 (formula.exps 0) ⟨true,(76/5),(157/10)⟩ = true := by decide +kernel

theorem part2_26 : single data 3648 (formula.exps 0) ⟨true,(157/10),(81/5)⟩ = true := by decide +kernel

theorem part2_27 : single data 3648 (formula.exps 0) ⟨true,(81/5),(86/5)⟩ = true := by decide +kernel

theorem part2_28 : single data 3648 (formula.exps 0) ⟨true,(86/5),(91/5)⟩ = true := by decide +kernel

theorem part2_29 : single data 3648 (formula.exps 0) ⟨true,(91/5),(96/5)⟩ = true := by decide +kernel

theorem part2_30 : single data 3648 (formula.exps 0) ⟨true,(96/5),(101/5)⟩ = true := by decide +kernel

theorem part2_31 : single data 3648 (formula.exps 0) ⟨true,(101/5),(106/5)⟩ = true := by decide +kernel

theorem part2_32 : single data 3648 (formula.exps 0) ⟨true,(106/5),(111/5)⟩ = true := by decide +kernel

theorem part2_33 : single data 3648 (formula.exps 0) ⟨true,(111/5),(116/5)⟩ = true := by decide +kernel

theorem part2_34 : single data 3648 (formula.exps 0) ⟨true,(116/5),(121/5)⟩ = true := by decide +kernel

theorem part2_35 : single data 3648 (formula.exps 0) ⟨true,(121/5),(126/5)⟩ = true := by decide +kernel

theorem part2_36 : single data 3648 (formula.exps 0) ⟨true,(126/5),(131/5)⟩ = true := by decide +kernel

theorem part2_37 : single data 3648 (formula.exps 0) ⟨true,(131/5),(136/5)⟩ = true := by decide +kernel

theorem part2_38 : single data 3648 (formula.exps 0) ⟨true,(136/5),(141/5)⟩ = true := by decide +kernel

theorem part2_39 : single data 3648 (formula.exps 0) ⟨true,(141/5),(146/5)⟩ = true := by decide +kernel

theorem part2_40 : single data 3648 (formula.exps 0) ⟨true,(146/5),(151/5)⟩ = true := by decide +kernel

theorem part2_41 : single data 3648 (formula.exps 0) ⟨true,(151/5),(156/5)⟩ = true := by decide +kernel

theorem part2_42 : single data 3648 (formula.exps 0) ⟨true,(156/5),(161/5)⟩ = true := by decide +kernel

theorem part2_43 : single data 3648 (formula.exps 0) ⟨true,(161/5),(166/5)⟩ = true := by decide +kernel

theorem part2_44 : single data 3648 (formula.exps 0) ⟨true,(166/5),(171/5)⟩ = true := by decide +kernel

theorem part2_45 : single data 3648 (formula.exps 0) ⟨true,(171/5),(176/5)⟩ = true := by decide +kernel

theorem part2_46 : single data 3648 (formula.exps 0) ⟨true,(176/5),(181/5)⟩ = true := by decide +kernel

theorem part2_47 : single data 3648 (formula.exps 0) ⟨true,(181/5),(186/5)⟩ = true := by decide +kernel

theorem part2_48 : single data 3648 (formula.exps 0) ⟨true,(186/5),38⟩ = true := by decide +kernel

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
end Leech24.Cert.Theta5
