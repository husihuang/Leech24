import Leech24.IntrusionPacking

/-!
# All length, trace and deficit entries in Table F3
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

theorem table7 :
    4*param 7 2^2 = 1/16 ∧ total (param 7 2) = 705/1024 ∧
    2 - targetSq (param 7 2) = 260653/18980864 := by
  norm_num [param,total,targetSq,axial,tilt,delta,lengthSq,mass]

theorem table9 :
    4*param 9 2^2 = 1/25 ∧ total (param 9 2) = 1101/2500 ∧
    2 - targetSq (param 9 2) = 552181/49020000 := by
  norm_num [param,total,targetSq,axial,tilt,delta,lengthSq,mass]

theorem table25 :
    4*param 25 2^2 = 1/169 ∧ total (param 25 2) = 7437/114244 ∧
    2 - targetSq (param 25 2) = 2159519119/867546087200 := by
  norm_num [param,total,targetSq,axial,tilt,delta,lengthSq,mass]

theorem deep25 :
    sqRadius 25 7 = 64/25 ∧ param 25 7 = 7/57 ∧
    2 - targetSq (param 25 7) = 36753473743574/2704237127880075 := by
  norm_num [sqRadius,param,targetSq,axial,tilt,lengthSq,mass]

end
end Leech24.Intrusion
