import Leech24.RootHeight

/-!
# The root second moment and the height bound (E2)
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {L : Submodule ℤ Space} [DiscreteTopology L] {x y z u : Space} {n : ℕ}

def cox (L : Submodule ℤ Space) [DiscreteTopology L] : ℝ := (roots L).card / 24

def Isotropic (L : Submodule ℤ Space) [DiscreteTopology L] :=
  ∀ u : Space, (∑ y ∈ roots L, ⟪u,y⟫^2) = 2 * cox L * q u

theorem Grading.half_sum (g : Grading L x n) (u : Space) :
    (∑ y ∈ roots L, ⟪u,y⟫^2) = 2 * ∑ y ∈ positive L x, ⟪u,y⟫^2 := by
  have hh : (∑ y ∈ roots L, if 0 < ⟪x,-y⟫ then ⟪u,-y⟫^2 else 0) =
      ∑ y ∈ roots L, if 0 < ⟪x,y⟫ then ⟪u,y⟫^2 else 0 :=
    Finset.sum_bij' (fun a _ => -a) (fun b _ => -b)
      (fun _ ha => root_neg ha) (fun _ hb => root_neg hb)
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)
  rw [positive,Finset.sum_filter,two_mul]
  conv => rhs; lhs; rw [← hh]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [inner_neg_right,inner_neg_right,neg_sq]
  rcases lt_or_gt_of_ne (g.nonzero y hy) with hs|hs
  · simp [hs.not_gt,neg_pos.mpr hs]
  simp [hs,not_lt.mpr (neg_nonpos.mpr hs.le)]

theorem Grading.high (g : Grading L x n) (hi : Isotropic L)
    (hy : y ∈ positive L x) (hm : MaxRoot L x y) : ⟪y,rho L x⟫ = cox L - 1 := by
  have hh := hi y
  rw [g.half_sum,(root_mem.mp (positive_mem.mp hy).1).2] at hh
  have hs := height_sum L x y
  rw [← Finset.add_sum_erase _ _ hy,root_sq (positive_mem.mp hy).1] at hh hs
  have he (z) (hz : z ∈ (positive L x).erase y) : ⟪y,z⟫^2 = ⟪y,z⟫ := by
    obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
    rcases g.products hy hz hne.symm with h|h|h
    · linarith [hm z hz]
    · rw [h]; norm_num
    rw [h]; norm_num
  rw [Finset.sum_congr rfl he] at hh
  linarith

theorem Grading.height_upper (g : Grading L x n) (hi : Isotropic L) (hy : y ∈ positive L x) :
    ⟪y,rho L x⟫ ≤ cox L - 1 := by
  refine g.ascend (fun z => ⟪z,rho L x⟫ ≤ cox L - 1)
    (fun _ hz hm => (g.high hi hz hm).le) ?_ y hy
  intro v _ z hz hv
  rw [inner_add_left] at hv
  linarith [(g.height hz).1]

theorem Grading.cox_upper (g : Grading L x n) (hi : Isotropic L) (hu : u ∈ roots L) :
    cox L ≤ n := by
  have hs : (positive L x).Nonempty := by
    rcases g.sign hu with h|h
    · exact ⟨_,h⟩
    exact ⟨_,h⟩
  obtain ⟨v,hv,hm⟩ := (positive L x).exists_max_image (fun z => ⟪x,z⟫) hs
  have ht : MaxRoot L x v := by
    intro z hz
    by_contra! hneg
    have h₁ := positive_mem.mp hv
    have h₂ := positive_mem.mp hz
    have hne : v ≠ z := fun he => by rw [he,root_sq h₂.1] at hneg; norm_num at hneg
    have he : ⟪v,z⟫ = -1 := by rcases g.products hv hz hne with ha|ha|ha <;> linarith
    have ht := hm _ (positive_mem.mpr ⟨root_add h₁.1 h₂.1 he,
      by rw [inner_add_right]; exact add_pos h₁.2 h₂.2⟩)
    rw [inner_add_right] at ht
    linarith [h₂.2]
  linarith [g.high hi hv ht,(g.height hv).2,(g.range v hv).2]

end
end Leech24.Cover
