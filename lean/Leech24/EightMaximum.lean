import Leech24.SixImpossible
import Leech24.PeakBounds

/-!
# Every orbit attains an eight in one coordinate after scaling by the square root of eight
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Finset
open Matrix
open scoped Matrix
open Real (sqrt)
variable {i j l m : Ax} {x y : Space} {p : Fin 4 → Ax} {z : ZVec}
  {g : Aut} {s : ℝ}


theorem maximum_eight {f : Ax → ℕ} (h : Profile x f) (hq : q x = 64)
    (hp : Peak x |x i|) :
    ∃ e : Equiv.Perm Ax, |x (e 0)| = 8 := by
  obtain ⟨e,he⟩ := h.sorted
  have hb : |x i| ≤ (f (e 0):ℝ) := by
    rw [h.1]
    have hh := he (Fin.zero_le (e.symm i))
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at hh
    exact Nat.cast_le.mpr hh
  have ht : Peak x (f (e 0)) := fun g j => (hp g j).trans hb
  have h4 := ht.four_vec (i := e 0) (j := e 1) (l := e 2) (m := e 3)
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
  simp only [h.1] at h4
  have h1 : f (e 1) + f (e 2) + f (e 3) ≤ f (e 0) := by
    exact_mod_cast (show (f (e 1):ℝ) + f (e 2) + f (e 3) ≤ f (e 0) by linarith only [h4])
  rcases h.test he h1 with ha|⟨ha,hb,hc,hd⟩
  · exact ⟨e,by rw [h.1,ha]; norm_num⟩
  rw [ha,Nat.cast_ofNat] at ht
  exfalso
  apply ht.no_six hq (e.injective.comp (seat_inj 0))
  · change |x (e 0)| = 6; rw [h.1,ha]; norm_num
  · change |x (e 1)| = 2; rw [h.1,hb]; norm_num
  · change |x (e 2)| = 2; rw [h.1,hc]; norm_num
  change |x (e 3)| = 2; rw [h.1,hd]; norm_num

theorem axis_eq (h : q x = 64) (hx : x 0 = 8) : x = (8:ℝ) • basisVec 0 := by
  apply sub_eq_zero.mp
  apply q_eq_zero.mp
  rw [q_sub,h,q_smul,basis_norm,real_inner_smul_right,coord_right,hx]
  norm_num

theorem reach_axis {f : Ax → ℕ} (h : Profile x f) (hq : q x = 64)
    (hp : Peak x |x i|) : ∃ g : Aut, g.val x = (8:ℝ) • basisVec 0 := by
  obtain ⟨e,he⟩ := maximum_eight h hq hp
  let p := e ∘ seat 0
  obtain ⟨g,hg⟩ := align (e.injective.comp (seat_inj 0)) x
    (fun j => |x (p j)|) (fun j => (abs_abs _).symm)
  exact ⟨g,axis_eq ((iso_q g.val x).trans hq) ((hg 0).trans he)⟩

end
end Leech24.Symmetry
