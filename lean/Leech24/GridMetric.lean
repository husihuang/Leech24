import Leech24.IntegralGrid

/-!
# Minimum, evenness and the coordinate sum modulo two
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



theorem normNum_eq (v : ZVec) : normNum v = ∑ i, v i ^ 2 := by simp [normNum,dot,sq]

theorem norm_parity (v : ZVec) : 2 ∣ normNum v - tot v := by
  rw [normNum_eq,tot_eq,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have h : v i % 2 = 0 ∨ v i % 2 = 1 := by omega
  rcases h with h|h
  · obtain ⟨t,ht⟩ := (show (2:ℤ) ∣ v i by omega)
    rw [ht]; exact ⟨2*t^2-t, by ring⟩
  · obtain ⟨t,ht⟩ := (show (2:ℤ) ∣ v i-1 by omega)
    rw [show v i = 2*t+1 by omega]
    exact ⟨2*t^2+t,by ring⟩

theorem grid_even : EvenSq (grid : Set Space) := by
  rintro _ ⟨z,rfl,hz⟩
  obtain ⟨t,ht⟩ := (show (2:ℤ) ∣ normNum z by have := norm_parity z; omega)
  exact ⟨t,by rw [iv_norm,ht]; push_cast; rfl⟩

theorem grid_min : MinSq (grid : Set Space) 2 := by
  intro x hx hn
  obtain ⟨k,hk⟩ := grid_even x hx
  have h₁ : 0 < (k:ℝ) := by linarith [q_pos hn]
  have h₂ : (1:ℤ) ≤ k := by exact Int.add_one_le_of_lt (by exact_mod_cast h₁ : (0:ℤ) < k)
  linarith [(show (1:ℝ) ≤ k by exact_mod_cast h₂)]

def psi : Space →+ AddCircle (2:ℝ) where
  toFun x := ↑(∑ i, x i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem psi_iv (z : ZVec) : psi (iv z) = ↑((tot z):ℝ) := by
  change (↑(∑ i, iv z i):AddCircle (2:ℝ)) = _
  simp [tot_eq]

theorem psi_int (t : ℤ) : (↑(t:ℝ):AddCircle (2:ℝ)) = 0 ↔ 2 ∣ t := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z,hz⟩
    rw [zsmul_eq_mul,mul_comm] at hz
    exact ⟨z,by exact_mod_cast hz.symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,by rw [zsmul_eq_mul,mul_comm]; norm_cast⟩

theorem psi_iv_zero (z : ZVec) : psi (iv z) = 0 ↔ 2 ∣ tot z := by rw [psi_iv,psi_int]

theorem psi_grid {x : Space} (hx : x ∈ grid) : psi x = 0 := by
  obtain ⟨z,rfl,hz⟩ := hx
  exact (psi_iv_zero z).mpr hz

variable {N : Submodule ℤ Space} {x v : Space}

/-- The torus membership premise is essential in this equivalence. -/
theorem ExactGrid.legal (hN : ExactGrid N) (hx : x ∈ N) (h : ∃ z, v-x = iv z) :
    v ∈ N ↔ psi v = psi x := by
  obtain ⟨z,hz⟩ := h
  rw [← sub_eq_zero,← map_sub,hz,psi_iv_zero,← hN,hz.symm]
  exact ⟨fun hv => N.sub_mem hv hx,fun hv => by simpa using N.add_mem hv hx⟩

def quotientPsi {G : Type*} [AddCommGroup G] (p : Projection grid N G) :
    G →+ AddCircle (2:ℝ) where
  toFun g := psi (p.rep g)
  map_zero' := psi_grid ((p.kernel (p.sectionMap 0)).mp (p.project_section 0))
  map_add' x y := by
    obtain ⟨z,hz,he⟩ := p.rep_add x y
    rw [he,map_add,psi_grid hz,add_zero,map_add]

end
end Leech24.Frame
