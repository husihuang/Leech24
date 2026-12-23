import Leech24.ShellGenerators
import Leech24.HoleData25
import Leech24.AdjacentMeans
import Leech24.AutGroup

/-!
# The marked vector and its exact projection moment on the 25-cycle
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

open Matrix
open scoped Matrix
open Data25

def markedNum : ZVec :=
  ![2,0,0,2,0,0,0,0,0,0,0,2,4,0,2,2,0,-4,-2,0,-2,0,2,0]

def marked := siteNum markedNum

def prodNum (i : Fin 25) : ℤ := dot (offset 25 centerNum (sites 0 i)) markedNum

set_option maxHeartbeats 3000000
set_option maxRecDepth 60000

theorem marked_mem : marked ∈ Standard.Λ := site_mem _ (by decide +kernel)

theorem marked_q : q marked = 8 := by
  have he : dot markedNum markedNum = 64 := by decide +kernel
  rw [marked,q,← real_inner_self_eq_norm_sq,Stability.site_inner,he]
  norm_num

theorem total_num : (∑ i, prodNum i ^ 2) = 1177600 := by decide +kernel

def Y (l : Fin 25) := hole25.hole.y 0 l

theorem Yq (i : Fin 25) : q (Y i) = 2 := hole25.length _ _

theorem projection (i : Fin 25) :
    ⟪Y i, (sqrt 8)⁻¹ • marked⟫^2 = (prodNum i:ℝ)^2 / (8*200^2) := by
  change ⟪relative 25 centerNum (sites 0 i), (sqrt 8)⁻¹ • siteNum markedNum⟫^2 = _
  rw [relative_eq,real_inner_smul_left,real_inner_smul_right,Stability.site_inner,
    mul_pow,mul_pow,inv_pow (sqrt _),Real.sq_sqrt (by norm_num),prodNum]
  push_cast
  ring

theorem eq_F8 : marked ∈ Standard.Λ ∧ q marked = 8 ∧
    mean (fun i => ⟪Y i, (sqrt 8)⁻¹ • marked⟫^2) = 92/625 := by
  refine ⟨marked_mem,marked_q,?_⟩
  have he : (∑ i, (prodNum i:ℝ)^2) = 1177600 := by exact_mod_cast total_num
  simp only [mean,projection,← sum_div,he]
  norm_num

end
end Leech24.Simplex
