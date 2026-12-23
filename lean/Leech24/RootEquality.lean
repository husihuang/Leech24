import Leech24.RootMoment

/-!
# Equality in the height inequality forces the first cyclic layer to surround zero
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} [DiscreteTopology L] {x y z u : Space} {n : ℕ}

theorem Grading.equal_height (g : Grading L x n) (hi : Isotropic L) (hc : cox L = n)
    (hy : y ∈ positive L x) : ⟪y,rho L x⟫ = ⟪x,y⟫ := by
  refine g.ascend (fun z => ⟪z,rho L x⟫ = ⟪x,z⟫) ?_ ?_ y hy
  · intro z hz hm
    linarith [g.high hi hz hm,(g.height hz).2,(g.range z hz).2]
  intro v hv z hz he
  rw [inner_add_left,inner_add_right] at he
  linarith [(g.height hv).2,(g.height hz).2]

theorem Grading.side (g : Grading L x n) (hi : Isotropic L) (hc : cox L = n)
    (hb : ∀ z ∈ roots L, ⟪x,z⟫ = 1 → 0 ≤ ⟪z,u⟫)
    (hy : y ∈ positive L x) : 0 ≤ ⟪y,u⟫ := by
  refine decompose (L := L) (x := x) (fun z => 0 ≤ ⟪z,u⟫) ?_ ?_ y hy
  · intro v hv hs
    exact hb v (positive_mem.mp hv).1 ((g.equal_height hi hc hv).symm.trans
      (g.simple_height hv hs))
  intro v _ z _ hv hz
  rw [inner_add_left]
  exact add_nonneg hv hz

theorem Grading.surround (g : Grading L x n) (hi : Isotropic L) (hc : cox L = n)
    (hb : ∀ z ∈ roots L, ⟪x,z⟫ = 1 ∨ ⟪x,z⟫ = 1-n → 0 ≤ ⟪z,u⟫)
    (hy : y ∈ positive L x) : ⟪y,u⟫ = 0 := by
  have ht : ∀ z ∈ positive L x, 0 ≤ ⟪z,u⟫ :=
    fun _ hz => g.side hi hc (fun _ h₁ h₂ => hb _ h₁ (Or.inl h₂)) hz
  refine g.ascend (fun z => ⟪z,u⟫ = 0) ?_ ?_ y hy
  · intro z hz hm
    have h₁ := g.equal_height hi hc hz
    have h₂ := g.high hi hz hm
    have h₃ := hb _ (root_neg (positive_mem.mp hz).1)
      (Or.inr (by rw [inner_neg_right]; linarith))
    rw [inner_neg_left] at h₃
    linarith [ht _ hz]
  intro v hv z hz hh
  rw [inner_add_left] at hh
  linarith [ht v hv,ht z hz]

theorem Grading.rigid (g : Grading L x n) (hi : Isotropic L) (hc : cox L = n)
    (hn : 0 < n) (hb : ∀ z ∈ roots L, ⟪x,z⟫ = 1 ∨ ⟪x,z⟫ = 1-n → 0 ≤ ⟪z,u⟫) :
    u = 0 := by
  have he (v) (hv : v ∈ roots L) : ⟪u,v⟫^2 = 0 := by
    rw [real_inner_comm]
    rcases g.sign hv with ha|ha
    · rw [g.surround hi hc hb ha]; norm_num
    have hh := g.surround hi hc hb ha
    rw [inner_neg_left,neg_eq_zero] at hh
    rw [hh]; norm_num
  have ht := (hi u).symm.trans (Finset.sum_eq_zero he)
  rw [hc] at ht
  exact q_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by positivity))

end
end Leech24.Cover
