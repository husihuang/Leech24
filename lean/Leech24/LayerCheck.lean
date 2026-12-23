import Leech24.LayerPrice

/-!
# Soundness of the rational single-layer test
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

abbrev PriceOK (l : ℚ) (z : PriceData) :=
  reward l 1 z.2 < (z.1:ℚ) ∧ ∀ u : Fin 7, 2 ≤ u.val →
    (u.val:ℚ) ≤ 4*l-8/7 → reward l (1-(u.val:ℚ)/(2*l)) z.2 ≤ -1

theorem price_diagonal {l : ℚ} {z : PriceData} (h : PriceOK l z) :
    reward (l:ℝ) 1 z.2 < (z.1:ℝ) := by
  have hh : ((reward l 1 z.2:ℚ):ℝ) < ((z.1:ℚ):ℝ) := Rat.cast_lt.mpr h.1
  rw [reward_cast,Rat.cast_one,Rat.cast_natCast] at hh
  exact hh

theorem price_off {l : ℚ} {z : PriceData} (h : PriceOK l z) (hu : (l:ℝ) < 9/5)
    {d : ℝ} (hd : integral d) (h₁ : 2 ≤ d) (h₂ : d ≤ 4*(l:ℝ)-8/7) :
    reward (l:ℝ) (1-d/(2*l)) z.2 ≤ -1 := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 2 ≤ a := by exact_mod_cast h₁
  have hb : a < 7 := by exact_mod_cast (show (a:ℝ) < 7 by linarith)
  let u : Fin 7 := ⟨a.toNat,by omega⟩
  have he : ((u.val:ℚ):ℝ) = (a:ℝ) := by
    rw [Rat.cast_natCast,← Int.cast_natCast,show (u.val:ℤ) = a by dsimp [u]; omega]
  have ht : (u.val:ℚ) ≤ 4*l-8/7 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [he]
    push_cast
    exact h₂
  have hr : ((reward l (1-(u.val:ℚ)/(2*l)) z.2:ℚ):ℝ) ≤ ((-1:ℚ):ℝ) :=
    Rat.cast_le.mpr (h.2 u (by dsimp [u]; omega) ht)
  rw [reward_cast] at hr
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,he,
    Rat.cast_neg] at hr
  exact hr

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : Space →ₗ[ℝ] V} {l : ℚ} {z : PriceData}

theorem layer_capacity (hF : LayerControl F) (hl : 0 < (l:ℝ)) (hu : (l:ℝ) < 9/5)
    (h : PriceOK l z) (x : ι → Space) (hx : ∀ i, q (x i) = (l:ℝ))
    (hm : ∀ i, 2 ≤ q (F (x i)))
    (hs : ∀ i j, i ≠ j → integral (q (x i-x j)) ∧
      2 ≤ q (x i-x j) ∧ q (x i-x j) ≤ 4*(l:ℝ)-8/7) :
    Fintype.card ι ≤ z.1 := by
  refine capacity_of_total (fun i => unitDir l (x i)) (fun i => ?_) _
    (total_reward hF hl hu x hx hm z.2) (price_diagonal h) ?_
  · rw [unit_q _ hl,hx,div_self hl.ne']
  intro i j hn
  obtain ⟨ha,hb,hc⟩ := hs i j hn
  rw [unit_sep hl (hx i) (hx j)]
  exact price_off h hu ha hb hc

end
end Leech24.Frame
