import Leech24.MarkedTransport
import Leech24.AllSeeds

/-!
# All starting values for the relaxed theta bounds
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

theorem marked_tab0 : Seed.MarkedValid 10 ⟨183/100,1580/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 183/100) (u := 1580/10000) (Theta2.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab1 : Seed.MarkedValid 10 ⟨211/100,620/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 211/100) (u := 620/10000) (Theta3.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab2 : Seed.MarkedValid 12 ⟨160/100,4340/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 160/100) (u := 4340/10000) (Theta4.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab3 : Seed.MarkedValid 14 ⟨160/100,2750/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 160/100) (u := 2750/10000) (Theta4.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab4 : Seed.MarkedValid 16 ⟨160/100,2540/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 160/100) (u := 2540/10000) (Theta4.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab5 : Seed.MarkedValid 18 ⟨127/100,6379/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 127/100) (u := 6379/10000) (Theta5.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab6 : Seed.MarkedValid 18 ⟨133/100,5327/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 133/100) (u := 5327/10000) (Theta6.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab7 : Seed.MarkedValid 18 ⟨138/100,4722/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 138/100) (u := 4722/10000) (Theta7.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab8 : Seed.MarkedValid 18 ⟨142/100,4362/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 142/100) (u := 4362/10000) (Theta8.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab9 : Seed.MarkedValid 18 ⟨146/100,4081/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 146/100) (u := 4081/10000) (Theta9.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab10 : Seed.MarkedValid 18 ⟨150/100,3862/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 150/100) (u := 3862/10000) (Theta10.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab11 : Seed.MarkedValid 18 ⟨154/100,3688/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 154/100) (u := 3688/10000) (Theta11.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_tab12 : Seed.MarkedValid 18 ⟨158/100,3551/10000⟩ := by
  intro D _ _ ρ h
  exact h.normalized_bound (a := 158/100) (u := 3551/10000) (Theta12.regions.extend (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked_seedBook_valid : MarkedBookValid := by
  simp only [MarkedBookValid,seedBook,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨marked_tab0,marked_tab1,marked_tab2,marked_tab3,marked_tab4,marked_tab5,marked_tab6,marked_tab7,marked_tab8,marked_tab9,marked_tab10,marked_tab11,marked_tab12⟩

end
end Leech24.Auxiliary
