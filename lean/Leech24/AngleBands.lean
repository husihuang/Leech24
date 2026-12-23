import Leech24.AngleMajorant
import Leech24.PairAngle

/-!
# Verification of the edge majorant in Appendix A.5

The radial coordinate is d = 8 − q. The test includes the full one-sided
weight at q = 8. Each open band and both extreme endpoints are covered.
-/
namespace Leech24.Cert.Angle
open Radial Radial.Edge
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

def cuts : List ℚ := [(1/2),1,(3/2),(7/4),(15/8),(61/32),(31/16),2,(5/2),3,(7/2),(11/3),(15/4),(91/24),(61/16),(23/6),4]

theorem step0 : angleTest data 11120 ⟨true,0,(1/2)⟩ = true := by decide +kernel

theorem step1 : angleTest data 11120 ⟨true,(1/2),1⟩ = true := by decide +kernel

theorem step2 : angleTest data 11120 ⟨true,1,(3/2)⟩ = true := by decide +kernel

theorem step3 : angleTest data 11120 ⟨true,(3/2),(7/4)⟩ = true := by decide +kernel

theorem step4 : angleTest data 11120 ⟨true,(7/4),(15/8)⟩ = true := by decide +kernel

theorem step5 : angleTest data 11120 ⟨true,(15/8),(61/32)⟩ = true := by decide +kernel

theorem step6 : angleTest data 11120 ⟨true,(61/32),(31/16)⟩ = true := by decide +kernel

theorem step7 : angleTest data 11120 ⟨true,(31/16),2⟩ = true := by decide +kernel

theorem step8 : angleTest data 11120 ⟨true,2,(5/2)⟩ = true := by decide +kernel

theorem step9 : angleTest data 11120 ⟨true,(5/2),3⟩ = true := by decide +kernel

theorem step10 : angleTest data 11120 ⟨true,3,(7/2)⟩ = true := by decide +kernel

theorem step11 : angleTest data 11120 ⟨true,(7/2),(11/3)⟩ = true := by decide +kernel

theorem step12 : angleTest data 11120 ⟨true,(11/3),(15/4)⟩ = true := by decide +kernel

theorem step13 : angleTest data 11120 ⟨true,(15/4),(91/24)⟩ = true := by decide +kernel

theorem step14 : angleTest data 11120 ⟨true,(91/24),(61/16)⟩ = true := by decide +kernel

theorem step15 : angleTest data 11120 ⟨true,(61/16),(23/6)⟩ = true := by decide +kernel

theorem step16 : angleTest data 11120 ⟨true,(23/6),4⟩ = true := by decide +kernel

theorem verified : fullChain (angleTest data 11120) true 4 0 cuts = true :=
  (full_intro (by decide +kernel) (cons_chain step0 (cons_chain step1 (cons_chain step2 (cons_chain step3 (cons_chain step4 (cons_chain step5 (cons_chain step6 (cons_chain step7 (cons_chain step8 (cons_chain step9 (cons_chain step10 (cons_chain step11 (cons_chain step12 (cons_chain step13 (cons_chain step14 (cons_chain step15 (cons_chain step16 (chain_nil (by decide +kernel))))))))))))))))))))

theorem at_zero : data.P0 ≤ 2385693/1000000 ∧ 2006623/1000000 ≤ data.H0 := by
  decide +kernel

end
end Leech24.Cert.Angle
