import Leech24.IntrusionPacking

/-!
# Normalizing the weights of an arbitrary displacement and testing its cost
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

variable {μ c : ℝ} {w : Fin r → Fin n → ℝ}

def Normalized (w : Fin r → Fin n → ℝ) :=
  (∀ a i, 0 ≤ w a i) ∧ (∀ a, ∃ i, w a i = 0)

omit [NeZero r] in
theorem normalize (H : Hole Standard.Λ (Fin r) (Fin n)) (w : Fin r → Fin n → ℝ) :
    ∃ v, Normalized v ∧ (∀ x, H.response v x = H.response w x) ∧
      ((∀ a i, 0 ≤ w a i) → Hole.cost v ≤ Hole.cost w) := by
  have he (a : Fin r) : ∃ i, ∀ j, w a i ≤ w a j := by
    obtain ⟨i,_,hi⟩ := univ.exists_min_image (w a) univ_nonempty
    exact ⟨i,fun j => hi j (mem_univ _)⟩
  choose i hi using he
  let b := fun a => w a (i a)
  refine ⟨fun a j => w a j - b a,⟨fun a j => sub_nonneg.mpr (hi a j),
    fun a => ⟨i a,sub_self _⟩⟩,H.response_sub w b,fun hh => ?_⟩
  unfold Hole.cost
  exact sum_le_sum fun a _ => div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
    sub_le_self _ (hh a (i a))) (Nat.cast_nonneg _)

theorem weights (hf : Family r n) (hg : IsGram H.y)
    (P : Space ≃L[ℝ] Space) (d : Space) (hp : 0 < μ) :
    ∃ w, Normalized w ∧ ∀ y, 2*⟪P y,d⟫ = μ*H.response w y := by
  let v := (2/μ) • pull P d
  obtain ⟨w,hw,he,_⟩ := normalize H (coord H v)
  refine ⟨w,hw,fun y => ?_⟩
  rw [he]
  have hh : H.response (coord H v) y = ⟪y,v⟫ := by
    conv => rhs; rhs; rw [← hf.coord_expansion hg v]
    simp only [Hole.response,inner_sum,real_inner_smul_right]
  rw [hh,show v = (2/μ) • pull P d from rfl,real_inner_smul_right,pull_eq]
  field_simp

theorem over_budget (hx : Outer H x) (hp : 0 < μ) (hc : 0 ≤ c)
    (hl : ∀ y, (1-c*μ)*q y ≤ q (P y)) (hw : ∀ a i, 0 ≤ w a i)
    (he : ∀ y, 2*⟪P y,d⟫ = μ*H.response w y) (ht : distanceSq P d x < 2) :
    Hole.budget n μ c < Hole.cost w := by
  obtain ⟨k,m,hk,hq,_,hm⟩ := H.shell standard_min standard_even hx.1 hx.2
  let R := ∑ a, ∑ i, w a i * (m a i : ℝ)
  have hR : 0 ≤ R := sum_nonneg fun a _ => sum_nonneg fun i _ =>
    mul_nonneg (hw a i) (Nat.cast_nonneg _)
  have hy := he x
  rw [H.response_shell w x k m hm] at hy
  rw [Fintype.card_fin] at hq
  have hh := Hole.exterior_lower (len_pos n).ne' hp hc (le_refl 0) hR hk hq (hl x) hy
  unfold distanceSq at ht
  by_contra! h
  have ht' : 0 ≤ μ*k*(Hole.budget n μ c - Hole.cost w - 0) :=
    mul_nonneg (by positivity) (by linarith only [h])
  linarith only [hh,ht,ht']

theorem OneAxis.strict_weights (h : OneAxis P x s) (hx : Outer H x)
    (hf : Family r n) (hg : IsGram H.y) (S : Strain P) :
    ∃ w, Normalized w ∧ (∀ y, 2*⟪P y,shift P x s⟫ = S.μ*H.response w y) ∧
      (∀ a i, lap (w a) i < loss S H a i) ∧
      ∀ c, 0 ≤ c → (∀ y, (1-c*S.μ)*q y ≤ q (P y)) → Hole.budget n S.μ c < Hole.cost w := by
  obtain ⟨w,hw,he⟩ := weights hf hg P (shift P x s) S.pos
  refine ⟨w,hw,he,fun a i => ?_,fun c hc hl =>
    over_budget hx S.pos hc hl hw.1 he h.enters⟩
  have hh := (h.eq_F17 hx.1).2 _ (H.site a i) (hx.2 a i).symm
  rw [distanceSq,q_sub,he,response_lap hg,loss_formula S H] at hh
  apply lt_of_mul_lt_mul_left _ S.pos.le
  linarith only [hh,pow_pos h.small.pos 4]

end
end Leech24.Intrusion
