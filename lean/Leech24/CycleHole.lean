import Leech24.SiteTest
import Leech24.Displacement

/-!
# From integer certificates to a balanced hole with a complete list of sites
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {a b : Fin r} {y : Fin r → Fin n → Space}

structure Witness (r n : ℕ) [NeZero n] where
  centerNum : ZVec
  sites : Fin r → Fin n → ZVec
  dim : r*n = 24+r
  diagonal : ∀ i : Fin n, edge i i = 2
  multiple : CheckSite centerNum
  valid : ∀ a i, CheckSite (sites a i)
  inner : ∀ a i b j, dot (offset n centerNum (sites a i)) (offset n centerNum (sites b j))
     = 8*(n:ℤ)^2 * gram a i b j

namespace Witness
variable (W : Witness r n)

def rel (a : Fin r) (i : Fin n) := relative n W.centerNum (W.sites a i)

theorem metric : IsGram W.rel := by
  intro a i b j
  rw [rel,rel,relative_inner,W.inner]
  push_cast
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem length (a : Fin r) (i : Fin n) : q (W.rel a i) = 2 := by
  rw [q,← real_inner_self_eq_norm_sq,W.metric a i a i,gram,if_pos rfl,W.diagonal]
  norm_num

def hole : Hole Standard.Λ (Fin r) (Fin n) where
  center := ctr n W.centerNum
  y := W.rel
  site a i := by
    rw [rel,relative,add_sub_cancel]
    exact site_mem _ (W.valid a i)
  radius := W.length
  balanced := W.metric.balanced
  total := W.metric.total W.dim

theorem multiple_mem : (n:ℝ) • W.hole.center ∈ Standard.Λ := by
  change (n:ℝ) • ctr n W.centerNum ∈ Standard.Λ
  rw [ctr,smul_inv_smul₀ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]
  exact site_mem _ W.multiple

theorem nearest [NeZero r] (x : Space) (hx : x ∈ Standard.Λ) :
    q (x - W.hole.center) ≤ 2 ↔ ∃ a i, x = siteNum (W.sites a i) := by
  rw [W.hole.nearest_iff standard_min standard_even (by simpa [add_comm] using hx)]
  change (∃ a i, x - ctr n W.centerNum = siteNum (W.sites a i) - ctr n W.centerNum) ↔ _
  simp
end Witness

end
end Leech24.Cycles
