import Leech24.CycleGraph

/-!
# The full rank of the nearest-point configuration from the cycle Gram matrices
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {a b : Fin r} {y : Fin r → Fin n → Space}

def IsGram (y : Fin r → Fin n → Space) :=
  ∀ a i b j, ⟪y a i,y b j⟫ = (gram a i b j : ℝ)

theorem IsGram.balanced (h : IsGram y) (a : Fin r) :
    ∑ i, y a i = 0 := by
  apply q_eq_zero.mp
  rw [q,← real_inner_self_eq_norm_sq,sum_inner]
  refine sum_eq_zero fun i _ => ?_
  rw [inner_sum]
  simp only [h _ _ _ _,gram]
  exact edge_sum i

def synth (y : Fin r → Fin n → Space) :
    (Fin r → Fin n → ℝ) →ₗ[ℝ] Space × (Fin r → ℝ) where
  toFun c := (∑ a, ∑ i, c a i • y a i,fun a => ∑ i, c a i)
  map_add' c d := by
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
    rfl
  map_smul' t c := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    apply Prod.ext
    · simp only [Prod.smul_fst,Finset.smul_sum,smul_smul]
    · ext; simp [mul_sum]

theorem IsGram.apply (h : IsGram y) (c : Fin r → Fin n → ℝ) (a : Fin r) (i : Fin n) :
    ⟪y a i, (synth y c).1⟫ = lap (c a) i := by
  change ⟪y a i, ∑ b, ∑ j, c b j • y b j⟫ = _
  simp only [inner_sum,real_inner_smul_right,h _ _ _ _]
  rw [← gram_apply c a i]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem IsGram.independent (h : IsGram y) : Function.Injective (synth y) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro c hc
  have he (a : Fin r) (i : Fin n) : c a i = c a 0 := by
    apply lap_const
    intro j
    rw [← h.apply,hc,Prod.fst_zero,inner_zero_right]
  ext a i
  have hh : ∑ j, c a j = 0 := congrFun (congrArg Prod.snd hc) a
  simp_rw [he a] at hh
  rw [sum_const,nsmul_eq_mul,mul_eq_zero] at hh
  exact (he a i).trans (hh.resolve_left (by exact_mod_cast Fintype.card_ne_zero))

theorem IsGram.total (h : IsGram y) (hd : r*n = 24+r) (x : Space)
    (hx : ∀ a i, ⟪x,y a i⟫ = 0) : x = 0 := by
  have he : finrank ℝ (Fin r → Fin n → ℝ) = finrank ℝ (Space × (Fin r → ℝ)) := by
    simp [finrank_prod,Module.finrank_pi_fintype,Space,Ax,hd]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp h.independent
  obtain ⟨c,hc⟩ := hs (x,0)
  have hh : (∑ a, ∑ i, c a i • y a i) = x := congrArg Prod.fst hc
  apply q_eq_zero.mp
  rw [q,← real_inner_self_eq_norm_sq]
  conv => lhs; rhs; rw [← hh]
  simp only [inner_sum,real_inner_smul_right,hx,mul_zero,sum_const_zero]

end
end Leech24.Cycles
