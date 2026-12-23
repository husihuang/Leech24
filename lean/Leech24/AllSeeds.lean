import Leech24.FirstSeed
import Leech24.RowTheta3
import Leech24.RowTheta4
import Leech24.RowTheta5
import Leech24.RowTheta6
import Leech24.RowTheta7
import Leech24.RowTheta8
import Leech24.RowTheta9
import Leech24.RowTheta10
import Leech24.RowTheta11
import Leech24.RowTheta12

/-!
# All thirteen starting bounds for the theta translation
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

variable {D : Submodule ℤ Space} [DiscreteTopology D] [IsZLattice ℝ D]
  {j : ℕ} {ρ : ℝ} {R : Recipe}

open Short
theorem tab1 : Seed.Valid 10 ⟨211/100,620/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 211/100) (u := 620/10000) Theta3.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab2 : Seed.Valid 12 ⟨160/100,4340/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 160/100) (u := 4340/10000) Theta4.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab3 : Seed.Valid 14 ⟨160/100,2750/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 160/100) (u := 2750/10000) Theta4.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab4 : Seed.Valid 16 ⟨160/100,2540/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 160/100) (u := 2540/10000) Theta4.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab5 : Seed.Valid 18 ⟨127/100,6379/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 127/100) (u := 6379/10000) Theta5.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab6 : Seed.Valid 18 ⟨133/100,5327/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 133/100) (u := 5327/10000) Theta6.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab7 : Seed.Valid 18 ⟨138/100,4722/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 138/100) (u := 4722/10000) Theta7.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab8 : Seed.Valid 18 ⟨142/100,4362/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 142/100) (u := 4362/10000) Theta8.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab9 : Seed.Valid 18 ⟨146/100,4081/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 146/100) (u := 4081/10000) Theta9.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab10 : Seed.Valid 18 ⟨150/100,3862/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 150/100) (u := 3862/10000) Theta10.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab11 : Seed.Valid 18 ⟨154/100,3688/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 154/100) (u := 3688/10000) Theta11.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tab12 : Seed.Valid 18 ⟨158/100,3551/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 158/100) (u := 3551/10000) Theta12.regions
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seedBook_valid : BookValid := by
  simp only [BookValid,seedBook,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨tab0,tab1,tab2,tab3,tab4,tab5,tab6,tab7,tab8,tab9,tab10,tab11,tab12⟩

end
end Leech24.Auxiliary
