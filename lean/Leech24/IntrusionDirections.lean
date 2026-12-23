import Leech24.BridgeVector

/-!
# Choosing the directions for any designated second-shell point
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

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}
variable {c g : Fin r} {v w f : Space} {B : ℝ}

structure Directions (H : Hole Standard.Λ (Fin r) (Fin n)) (x : Space) where
  v : Space
  w : Space
  z : Space
  f : Space
  qv : q v = 82
  qw : q w = 70
  qz : q z = 2
  qf : q f = 4
  fm : f ∈ Standard.Λ
  zm : (2:ℝ) • z ∈ Standard.Λ
  vw : ⟪v,w⟫ = 0
  vz : ⟪v,z⟫ = 0
  wz : ⟪w,z⟫ = 0
  wf : ⟪w,f⟫ = 0
  zf : ⟪z,f⟫ = 2
  zn : ∀ a i, |⟪z,H.y a i⟫| ≤ 1
  wn : ∀ a i, 25 * ⟪v,H.y a i⟫ ≤ ⟪w,H.y a i⟫^2
  vf : ∀ y, Level H y 1 → ⟪v,y⟫ ≤ 28/n
  vx : ⟪v,x⟫ = 56/n
  wx : ⟪w,x⟫ = 0

theorem Compact.directions (h : Compact r n) (hg : IsGram H.y) (hx : Level H x 2) :
    Nonempty (Directions H x) := by
  obtain ⟨a,i,h₁,h₂,h₃,h₄⟩ := h.gap hg hx
  obtain ⟨b,c,hab,hac,hbc⟩ := h.others a
  obtain ⟨hq,hw,ho⟩ := h.pairing hg a i
  obtain ⟨hm,hz,hf⟩ := h.bridge_basic hg hbc
  obtain ⟨h₅,h₆⟩ := bridge_perp hg hab hac i
  refine ⟨longVec H a i,skewVec H a i,bridge H b c,crossVec H b,
    hq,hw,hz,(h.short hg b).2,(h.short hg b).1,hm,ho,h₅,h₆,(cross_perp hg hab i).2.1,hf,
    h.bridge_bound hg hbc,fun d j => h.site_bound hg a d i j,fun _ hy => long_first hy a i,
    ?_,?_⟩
  · rw [real_inner_comm,longVec]
    simp only [inner_add_right,real_inner_smul_right,h₁,h₂,h₃,h₄]; ring
  rw [real_inner_comm,skewVec]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,h₁,h₂,h₃,h₄]; ring

omit [NeZero r] [NeZero n] in
theorem Directions.root_bound (D : Directions H x) (hy : y ∈ Standard.Λ) (hq : q y = 4) :
    |⟪D.z,y⟫| ≤ 2 := by
  have he : q ((2:ℝ) • D.z) = 8 := by rw [q_smul,D.qz]; norm_num
  have hn : (2:ℝ) • D.z ≠ y := fun hj => by rw [hj,hq] at he; norm_num at he
  have hm : (2:ℝ) • D.z ≠ -y := fun hj => by rw [hj,q_neg,hq] at he; norm_num at he
  have ha := standard_min _ (Standard.Λ.sub_mem D.zm hy) (sub_ne_zero.mpr hn)
  have hb := standard_min _ (Standard.Λ.add_mem D.zm hy) (by
    intro hj; exact hm (eq_neg_of_add_eq_zero_left hj))
  rw [q_sub,he,real_inner_smul_left,hq] at ha
  rw [q_add,he,real_inner_smul_left,hq] at hb
  exact abs_le.mpr ⟨by linarith only [hb],by linarith only [ha]⟩

end
end Leech24.Intrusion
