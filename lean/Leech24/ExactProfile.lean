import Leech24.ComparisonCorrect
import Leech24.ProfileCount

/-!
# When two choices per coordinate give the full coefficient
-/
namespace Leech24.Comparison
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Finset Ternary Counting
variable {f : Ax → ℕ} {p k t s b : ℕ} {B : ZVec} {u v : Choice} {h : ℤ}
  {i j : Ax} {S T : Finset Ax}

theorem close_steps (p : ℕ) (B : ZVec) : steps (p:ℤ) B = close p B := by
  funext i
  unfold steps increase close radiusAt
  rw [← Int.natCast_natAbs]
  omega

theorem near_unique (hd : degreeB p B u < p) : adjust B (touched u) false = u := by
  funext i
  have hh := (degree_single p B u i).trans_lt hd
  rw [adjust]
  by_cases hi : u i = 0
  · simp [touched_mem,hi]
  rw [if_pos (touched_mem.mpr hi)]
  rw [changeAt,if_neg hi] at hh
  by_cases hu : u i = 1
  · rw [if_pos hu] at hh
    rw [if_neg (by omega : ¬ B i < 0),hu]
    rfl
  rw [if_neg hu] at hh
  rw [if_pos (by omega : B i < 0)]
  have : u i = 2 := by omega
  exact this.symm

theorem near_flips (hr : Reduced p B) (he : 2 ∣ tot B) (hd : k < p) (h : ℤ) :
    Set.BijOn (fun T => adjust B T false)
      (↑(flips (steps p B) (tot B-2*h) k) : Set (Finset Ax))
      {u | 2 ∣ signB u - tag B h ∧ degreeB p B u = k} := by
  have hm (T : Finset Ax) :
      T ∈ flips (steps p B) (tot B-2*h) k ↔
      2 ∣ signB (adjust B T false) - tag B h ∧ degreeB p B (adjust B T false) = k := by
    rw [flips,mem_filter,mem_filter,phase_test,touched_adjust,degree_adjust hr,close_steps]
    simp only [mem_powerset,subset_univ,true_and,Bool.false_eq_true,if_false,phase,tag]
    omega
  refine ⟨fun T ht => (hm T).mp ht,?_,?_⟩
  · intro T _ U _ eq
    have hh := congrArg touched eq
    rwa [touched_adjust,touched_adjust] at hh
  intro u hu
  have hv := near_unique (p := p) (B := B) (u := u) (hu.2.trans_lt hd)
  exact ⟨touched u,(hm _).mpr (by rw [hv];exact hu),hv⟩

theorem low_flips (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (hs : s ≤ cutoff p) (hd : k < p) (hsq : s = Frame.energy B + 4*p*k) (h : ℤ) :
    (flips (steps p B) (tot B-2*h) k).card = (lifts p B h s).ncard := by
  have hi := (essential hr hp hs he hsq h).comp (near_flips hr he hd h)
  rw [← Set.ncard_coe_finset,← hi.image_eq,Set.ncard_image_of_injOn hi.injOn]

theorem layer_remainder (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (hs : s ≤ cutoff p) (h : ℤ) (ha : (lifts p B h s).Nonempty) :
    0 ≤ (s:ℤ)-normNum B ∧ ((s:ℤ)-normNum B) % (4*p) = 0 := by
  obtain ⟨a,ha⟩ := ha
  have ht : a ∈ through p B h s := ⟨_,le_rfl,ha⟩
  rw [all_options hp hr he hs] at ht
  obtain ⟨u,_,rfl⟩ := ht
  have hd : (s:ℤ)-normNum B = 4*p*(degreeB p B u:ℤ) := by
    rw [← ha.2.2,exact_cost hp hr,sq,Nat.cast_add,energy_int]
    push_cast
    ring
  rw [hd]
  exact ⟨mul_nonneg (mul_nonneg (by decide) (Int.natCast_nonneg p))
    (Int.natCast_nonneg _),Int.emod_eq_zero_of_dvd (dvd_mul_right _ _)⟩

/-- If the third choice in each coordinate is too expensive, the digit
extraction in the price tests already counts every integral lift. -/
theorem profile_exact (hp : family p) (hr : Reduced p B) (he : 2 ∣ tot B)
    (hs : s ≤ cutoff p) (hl : s < Frame.energy B + 4*p*p) (h : ℕ) :
    (overSet p B univ).count p h s = ((lifts p B h s).ncard:ℤ) := by
  let z := tot B-2*(h:ℤ)
  have hz : 2 ∣ z := dvd_sub he (dvd_mul_right _ _)
  rw [full_profile]
  simp only [Profile.count]
  split
  next hh =>
    let j := (((s:ℤ)-normNum B)/(4*p)).toNat
    have ht : (s:ℤ) = normNum B + 4*p*j := by
      rw [show (j:ℤ) = ((s:ℤ)-normNum B)/(4*p) from
          Int.toNat_of_nonneg (Int.ediv_nonneg hh.1 (by positivity)),
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hh.2)]
      ring
    have hj : s = Frame.energy B + 4*p*j := by
      rw [← energy_int] at ht
      exact_mod_cast ht
    have hd : j < p := by
      rw [hj,add_lt_add_iff_left] at hl
      exact lt_of_not_ge fun he => (not_le_of_gt hl) (Nat.mul_le_mul_left _ he)
    rw [flip_count _ hz,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]
    exact congrArg Nat.cast (low_flips hp hr he hs hd hj h)
  next hh =>
    have hn : lifts p B h s = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun ha => hh (layer_remainder hp hr he hs _ ha))
    simp [hn]

end
end Leech24.Comparison
