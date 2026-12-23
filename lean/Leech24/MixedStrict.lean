import Leech24.MixedLifts

/-!
# Uniqueness of each nearest lift including its exterior sign
-/
namespace Leech24.Mixed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Finset
variable {C : BCode} {O : Finset Ax} {ℓ i j : Ax} {x y : Space} {c d : Word} {z v : ZVec}

theorem nearest_coord (t : ℝ) (d : ℤ) (h : t^2 ≤ 1/4) :
    t^2 ≤ (t+d)^2 ∧ (t^2 = (t+d)^2 → d=0 ∨ t^2 = 1/4 ∧ d^2 = 1) := by
  by_cases hz : d = 0
  · simp [hz]
  have h1 : 1 ≤ d^2 := by
    rcases lt_or_gt_of_ne hz with hu|hu
    · have : d ≤ -1 := by omega
      nlinarith
    have : 1 ≤ d := by omega
    nlinarith
  have hp : (1:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast h1
  have he := sq_nonneg ((d:ℝ)+2*t)
  refine ⟨by linarith only [h,hp,he],?_⟩
  intro hx
  right
  have hd : (d:ℝ)^2 = 1 := by linarith only [h,hp,he,hx]
  exact ⟨by linarith only [h,hp,he,hx],by exact_mod_cast hd⟩

theorem strict_grid (hz : 2 ∣ tot z) (h : ∀ j, (x j)^2 ≤ 1/4)
    (ht : ∀ j, j ≠ i → (x j)^2 < 1/4) (he : q (x+iv z) ≤ q x) : z = 0 := by
  have hs (j : Ax) := nearest_coord (x j) (z j) (h j)
  have hh (j : Ax) (_ : j ∈ univ) : (x j)^2 ≤ (x j+(z j:ℝ))^2 := (hs j).1
  simp only [q_coord,PiLp.add_apply,iv_at] at he
  have hd := (sum_eq_sum_iff_of_le hh).mp (le_antisymm (sum_le_sum hh) he)
  have hq (j : Ax) := (hs j).2 (hd j (mem_univ _))
  have hzero (j : Ax) (hj : j ≠ i) : z j = 0 :=
    (hq j).resolve_right fun hv => (ht j hj).ne hv.1
  have hsum : tot z = z i := by
    rw [tot_eq,sum_eq_single i]
    · exact fun j _ hj => hzero j hj
    simp
  rw [hsum] at hz
  have hi : z i = 0 := by
    rcases hq i with hi|hi
    · exact hi
    have := congrArg (fun n : ℤ => n % 2) hi.2
    simp [sq,Int.mul_emod,Int.emod_eq_zero_of_dvd hz] at this
  exact funext fun j => by by_cases hj : j = i;exact hj.symm ▸ hi;exact hzero j hj

namespace Data

variable (h : Data C O ℓ i)
include h

theorem unique_lift (w : OnX C O) (hx : Legal i ℓ O w.val x) (hq : q x ≤ 5/4) :
    x = lift O i ℓ w.val := by
  obtain ⟨z,hz,rfl⟩ := hx
  have ha := parity h.toGolay w.property.1 i ℓ
  have he : g O i + (half w.val + iv z) =
      lift O i ℓ w.val + iv (z - offset i ℓ w.val) := by
    rw [lift,map_sub];abel
  rw [he,← h.lift_norm w] at hq
  have hz' : z - offset i ℓ w.val = 0 := by
    apply strict_grid (i := i) (x := lift O i ℓ w.val) _ _ _ hq
    · rw [map_sub];omega
    · intro j; rw [h.coord_sq]; split_ifs <;> norm_num
    · intro j hj; rw [h.coord_sq,if_neg hj]; split <;> norm_num
  rw [he,hz',map_zero,add_zero]

theorem nearest (w : OnX C O) :
    {x | Legal i ℓ O w.val x ∧ q x ≤ 5/4} = {lift O i ℓ w.val} := by
  ext x
  exact ⟨fun hx => h.unique_lift w hx.1 hx.2,
    fun hx => by rw [Set.mem_singleton_iff] at hx;subst x; exact ⟨h.legal w.property.1,(h.lift_norm w).le⟩⟩

end Data

end
end Leech24.Mixed
