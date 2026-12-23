import Leech24.QuarterAdmissible

/-!
# A pairwise Gram estimate eliminating all nearest quarter lifts
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {d : Word}

theorem quarter_sq_bound (hm : DistanceEight N) (o : code N) (ho : o.val = 1)
    (d : Word) (x y : code N) :
    ⟪quarter (d+x.val),quarter (d+y.val)⟫^2 ≤
      1/4 + (if y=x then 2 else 0) + (if y=o+x then 2 else 0) := by
  rw [quarter_inner,add_add_add_comm,double_word,zero_add]
  have hi : (1:Word) ∈ code N := ho ▸ o.property
  by_cases hz : x.val+y.val = 0
  · have he : y = x := Subtype.ext (add_inj_zero.mp hz).symm
    rw [hz,if_pos he]
    have hs : score 0 = 24 := by simp [score,wt]
    rw [hs]; split <;> norm_num
  by_cases hu : x.val+y.val = 1
  · have he : y = o+x := Subtype.ext (by
      rw [Submodule.coe_add,ho,← hu,add_comm x.val,add_assoc,double_word,add_zero])
    have hs : score 1 = -24 := by simpa [score,wt] using score_complement 0
    rw [hu,hs,if_pos he]
    split <;> norm_num
  have hh := score_gap hm hi ((code N).add_mem x.property y.property) hz hu
  split <;> split <;> nlinarith

theorem quarter_row (hm : DistanceEight N) (ho : (1:Word) ∈ code N)
    (d : Word) (s : Finset (code N)) (x : code N) :
    ∑ y ∈ s, ⟪quarter (d+x.val),quarter (d+y.val)⟫^2 ≤ s.card/4 + 4 := by
  let o : code N := ⟨1,ho⟩
  have h := Finset.sum_le_sum (s := s) fun y _ => quarter_sq_bound hm o rfl d x y
  refine h.trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.sum_ite_eq']
  split <;> split <;> linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Space →ₗ[ℝ] V}

theorem nearest_mass_limit (hm : DistanceEight N) (ho : (1:Word) ∈ code N)
    (hF : LargeImage N F) (hb : frobSq F ≤ (3/4)^2) (d : Word) (s : Finset (code N))
    (hs : ∀ x ∈ s, quarter (d+x.val) ∈ N) : s.card ≤ 20 := by
  let x : code N → Space := fun c => quarter (d+c.val)
  have hd (i) (hi : i ∈ s) : 1/2 ≤ dev F (x i) := by
    have he : q (x i) = 1.5 := quarter_norm _
    have hl := hF _ (hs i hi) (show x i ≠ 0 by intro h; rw [h,q_zero] at he; norm_num at he)
    change 2 ≤ q (F (x i)) at hl
    unfold dev
    linarith
  have ha := Finset.sum_le_sum hd
  rw [Finset.sum_const,nsmul_eq_mul] at ha
  have hu := Finset.sum_le_sum (s := s) (fun i _ => quarter_row hm ho d s i)
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  have h := (pow_le_pow_left₀ (by positivity) ha 2).trans
    ((frobenius_bound F s x).trans (mul_le_mul hb hu
      (by exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)))
  by_contra! hn
  have ht : (21:ℝ) ≤ s.card := by exact_mod_cast (show 21 ≤ s.card by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (α := ℝ) s.card)]

/-- The Frobenius inequality alone suffices for the final averaging step.
In particular no assumption on repeated columns or the trace is needed. -/
theorem no_nearest (hN : ExactGrid N) (hm : DistanceEight N) (hc : 81 ≤ Nat.card (code N))
    (hF : LargeImage N F) (hb : frobSq F ≤ (3/4)^2) : NoNearest N := by
  intro d hd
  have ha := accepted_mass hN d
  have ht := nearest_mass_limit hm (quarter_word hd) hF hb d (accepted N d)
    (fun i hi => (accepted_iff hN hd i).mp hi)
  omega

end
end Leech24.Frame
