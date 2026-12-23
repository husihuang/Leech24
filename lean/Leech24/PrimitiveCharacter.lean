import Leech24.PrimitiveCenter
import Leech24.ModelDual

/-!
# Self-duality and a lift of the primitive cyclic character
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} {n : ℕ} {c x y z : Space} {k j : ℤ}
variable {C : BCode} {h : Golay C}

def values (L : Submodule ℤ Space) (c : Space) (n : ℕ) : AddSubgroup ℤ where
  carrier := {k | ∃ x ∈ L, ∃ j : ℤ, ⟪(n:ℝ) • c,x⟫ = (k:ℝ) + n*j}
  zero_mem' := ⟨0,L.zero_mem,0,by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu,j,hj⟩ ⟨v,hv,k,hk⟩
    refine ⟨_,L.add_mem hu hv,j+k,?_⟩
    rw [inner_add_right,hj,hk]; push_cast; ring
  neg_mem' := by
    rintro a ⟨x,hx,k,hk⟩
    refine ⟨_,L.neg_mem hx,-k,?_⟩
    rw [inner_neg_right,hk]; push_cast; ring

theorem least_value (S : AddSubgroup ℤ) (hn : 0 < n) (hs : (n:ℤ) ∈ S) :
    ∃ m : ℕ, 0 < m ∧ (m:ℤ) ∈ S ∧ ∀ k ∈ S, (m:ℤ) ∣ k := by
  have he : ∃ m : ℕ, 0 < m ∧ (m:ℤ) ∈ S := ⟨n,hn,hs⟩
  let m := Nat.find he
  have hm : 0 < m ∧ (m:ℤ) ∈ S := Nat.find_spec he
  refine ⟨m,hm.1,hm.2,fun k hk => ?_⟩
  have hn' : 0 < (m:ℤ) := by exact_mod_cast hm.1
  have h₁ := Int.emod_nonneg k hn'.ne'
  have h₂ := Int.emod_lt_of_pos k hn'
  apply Int.dvd_of_emod_eq_zero
  by_contra hne
  have ht : k % (m:ℤ) ∈ S := by
    rw [Int.emod_def,mul_comm]
    exact S.sub_mem hk (S.zsmul_mem hm.2 _)
  exact Nat.find_min he (m := (k % (m:ℤ)).toNat) (show _ < m by omega)
    ⟨by omega,by rwa [Int.toNat_of_nonneg h₁]⟩

theorem Primitive.character (e : Primitive h.lattice c n) :
    ∃ u ∈ h.lattice, ∃ j : ℤ, ⟪(n:ℝ) • c,u⟫ = 1 + n*j := by
  have hs : (n:ℤ) ∈ values h.lattice c n := ⟨0,h.lattice.zero_mem,-1,by simp⟩
  obtain ⟨m,hm,ha,hb⟩ := least_value _ e.pos hs
  suffices m = 1 by
    obtain ⟨u,hu,j,hj⟩ := ha
    exact ⟨_,hu,j,by simpa only [this,Nat.cast_one,Int.cast_one] using hj⟩
  obtain ⟨r,he⟩ := Int.natCast_dvd_natCast.mp (hb _ hs)
  have hn := e.pos
  have hr : 0 < r := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at he; omega
  have hv : (r:ℝ) • c ∈ h.lattice := by
    change (r:ℝ) • c ∈ (h.lattice : Set Space)
    rw [← even_unimodular _ (even_lattice h) h.covolume]
    intro x hx
    obtain ⟨k,hk⟩ := (even_lattice h).self_dual_subset e.period x hx
    obtain ⟨w,hw⟩ := hb k ⟨x,hx,0,by simpa using hk⟩
    refine ⟨w,?_⟩
    rw [he,hw,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,real_inner_smul_left] at hk
    rw [real_inner_smul_left]
    apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne')
    rwa [← mul_assoc]
  by_contra hne
  apply e.exact_order r hr _ hv
  rw [he]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < m by omega) hr

end
end Leech24.Cover
