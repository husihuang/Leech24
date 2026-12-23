import Leech24.BandChain

/-!
# Finite certificates for a complete row of Table 1
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame

variable {a b g : ℚ} {d x t : ℝ} {s : Bool}

namespace Plan
variable {p : Plan}

open Cert Laguerre Intermediate Extraction
variable {A : PairData} {w : ℕ} {ls rs : List ℚ} {R : ℚ}

def origin (p : Plan) (A : PairData) (R : ℚ) :=
  decide (0 < A.H0) && decide (A.P0 - p.k*33554430 < R*A.H0)

structure Row (p : Plan) (A : PairData) (R : ℚ) : Prop where
  valid : p.Valid
  gap : 0 < p.gap
  pair : A.Good 10 (64/25) 0
  positive : 0 < A.H 0
  limit : A.P 0 - (p.k:ℝ)*33554430 < (R:ℝ)*A.H 0
  left : ∀ d : ℝ, p.gap ≤ d → d ≤ 4 → Band.Formula p A true d
  right : ∀ d : ℝ, p.gap ≤ d → d ≤ 2 → Band.Formula p A false d

theorem row_of_tests (ha : A.Good 10 (64/25) 0) (hp : p.check = true)
    (hg : 0 < p.gap) (ho : p.origin A R = true)
    (hl : fullChain (Band.densityCheck p A w) true 4 p.gap ls = true)
    (hr : fullChain (Band.densityCheck p A w) false 2 p.gap rs = true) : p.Row A R := by
  have hv := check_ok hp
  rw [origin,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ho
  refine ⟨hv,hg,ha,?_,?_,?_,?_⟩
  · rw [← A.real_H0]
    exact_mod_cast ho.1
  · rw [← A.real_H0,← A.real_P0]
    exact_mod_cast ho.2
  · intro d hd hu
    obtain ⟨i,j,hij,hb⟩ := full_ok hv.nonneg hl hd (by simpa using hu)
    exact Band.density_ok hv hij ((by exact_mod_cast hv.nonneg : 0 ≤ (p.gap:ℝ)).trans hd) hb
  · intro d hd hu
    obtain ⟨i,j,hij,hb⟩ := full_ok hv.nonneg hr hd (by simpa using hu)
    exact Band.density_ok hv hij ((by exact_mod_cast hv.nonneg : 0 ≤ (p.gap:ℝ)).trans hd) hb

end Plan

end
end Leech24.Radial
