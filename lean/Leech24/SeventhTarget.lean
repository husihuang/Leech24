import Leech24.SingleTarget
import Leech24.FirstWitness
import Leech24.TableF3

/-!
# The specific seventh-shell lattice point of Appendix F.8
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

open Matrix
open scoped Matrix

omit [NeZero r] in
theorem index_by_site (W : Witness r n) (z : ZVec) (hh : CheckSite z)
    (hk : 0 < k) (he : dot (offset n W.centerNum z) (offset n W.centerNum z) =
      16 * (n:ℤ) * (n+k)) :
    Level W.hole (relative n W.centerNum z) k := by
  have hq : q (relative n W.centerNum z) = sqRadius n k := by
    rw [q,← real_inner_self_eq_norm_sq,relative_inner,he,sqRadius]
    push_cast
    have hn := (len_pos n).ne'
    field_simp
    ring
  refine ⟨⟨?_,?_⟩,hq⟩
  · change ctr n W.centerNum + (siteNum z - ctr n W.centerNum) ∈ Standard.Λ
    rw [add_sub_cancel]
    exact site_mem z hh
  intro a i hj
  rw [hj,W.hole.radius,sqRadius] at hq
  have hp : (0:ℝ) < 2*k/n := by have := len_pos n; positivity
  linarith

def seventhNum : ZVec :=
  ![-2,0,2,2,2,0,0,0,-2,-2,-2,-2,0,0,0,2,2,2,2,2,0,-2,-2,-2]
def seventh := relative 25 Data25.centerNum seventhNum

set_option maxRecDepth 50000
set_option maxHeartbeats 1200000

theorem seventh_level : Level hole25.hole seventh 7 :=
  index_by_site hole25 seventhNum (by decide +kernel) (by decide) (by decide +kernel)

theorem misses_six_shells :
    ∃ (P : Space ≃L[ℝ] Space) (d : Space), Packing.packingRadius (Stability.deform P) = 1 ∧
      traceH P.toLinearMap < 0.735 ∧
      2-distanceSq P d seventh = 36753473743574/2704237127880075 ∧
      ∀ y, hole25.hole.center+y ∈ Standard.Λ → q y ≤ sqRadius 25 6 →
        2 < distanceSq P d y - q d := by
  obtain ⟨P,h,hp,ht,_,_,_,he,_,ho⟩ := isolate seventh_level (by decide)
  refine ⟨P,shift P seventh (param 25 7),hp,ht.trans_lt h.small.trace_bounds.2.2,
    by rw [he,deep25.2.2],fun y hy hq => ?_⟩
  have hn : y ≠ seventh := by
    intro hj
    rw [hj,seventh_level.2] at hq
    norm_num [sqRadius] at hq
  exact h.small.excess.1.trans_le (ho y hy hn)

end
end Leech24.Intrusion
