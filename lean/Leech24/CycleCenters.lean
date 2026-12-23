import Leech24.FirstNorm

/-!
# Existence and uniqueness of the center that equalizes distances within each cycle
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

variable {d e : Space}

def distanceSq (P : Space ≃L[ℝ] Space) (d x : Space) := q (P x - d)

def siteSq (H : Hole Standard.Λ (Fin r) (Fin n)) (P : Space ≃L[ℝ] Space)
    (a : Fin r) (i : Fin n) := q (P (H.y a i))

def radius (H : Hole Standard.Λ (Fin r) (Fin n)) (P : Space ≃L[ℝ] Space)
    (d : Space) (a : Fin r) := mean (siteSq H P a) + q d

def Equalizes (H : Hole Standard.Λ (Fin r) (Fin n)) (P : Space ≃L[ℝ] Space)
    (d : Space) := ∀ a i, distanceSq P d (H.y a i) = radius H P d a

omit [NeZero r] in
theorem mean_radius (H : Hole Standard.Λ (Fin r) (Fin n)) (P : Space ≃L[ℝ] Space)
    (d : Space) (a : Fin r) :
    mean (fun i => distanceSq P d (H.y a i)) = radius H P d a := by
  simp only [mean,radius,siteSq,distanceSq,q_sub,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← sum_inner,← map_sum,H.balanced,map_zero,inner_zero_left,mul_zero,
    sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ (len_pos n).ne']

omit [NeZero r] in
theorem equal_iff :
    Equalizes H P d ↔ ∀ a i j, distanceSq P d (H.y a i) = distanceSq P d (H.y a j) := by
  constructor
  · exact fun h a i j => (h a i).trans (h a j).symm
  intro h a i
  rw [← mean_radius,mean]
  simp only [← h a i,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (len_pos n).ne']

def pull (P : Space ≃L[ℝ] Space) (d : Space) := LinearMap.adjoint P.toLinearMap d

theorem pull_eq (P : Space ≃L[ℝ] Space) (x d : Space) : ⟪x,pull P d⟫ = ⟪P x,d⟫ :=
  LinearMap.adjoint_inner_right _ _ _

theorem pull_inj (P : Space ≃L[ℝ] Space) : Function.Injective (pull P) := by
  intro d e he
  apply ext_inner_left ℝ
  intro y
  obtain ⟨x,rfl⟩ := P.surjective y
  rw [← pull_eq,← pull_eq,he]

omit [NeZero n] [NeZero r] in
theorem Equalizes.unique (hd : Equalizes H P d) (he : Equalizes H P e) : d = e := by
  apply pull_inj P
  apply sub_eq_zero.mp
  apply H.total
  intro a i
  rw [real_inner_comm (H.y _ _),inner_sub_right,pull_eq,pull_eq]
  have h₁ := hd a i
  have h₂ := he a i
  rw [distanceSq,q_sub,radius] at h₁ h₂
  linarith only [h₁,h₂]

theorem Family.center (h : Family r n) (hg : IsGram H.y) (P : Space ≃L[ℝ] Space) :
    ∃! d, Equalizes H P d := by
  let w := fun a => solve (siteSq H P a)
  obtain ⟨d,hd⟩ := H.displacement P 1 w
  have he : Equalizes H P d := by
    intro a i
    rw [distanceSq,q_sub,hd,one_mul,response_lap hg,radius]
    change siteSq H P a i - lap (solve (siteSq H P a)) i + _ = _
    rw [h.solve_lap,sub_sub_cancel]
  exact ⟨d,he,fun _ h' => Equalizes.unique h' he⟩

end
end Leech24.ExteriorBounds
