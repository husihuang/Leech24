import Leech24.CycleVertex
import Mathlib.Analysis.Convex.KreinMilman

/-!
# A dual maximum exists and a vertex attains it on every cycle
-/
namespace Leech24.Cycles.Vertices
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Finset
variable {n : ℕ} [NeZero n] {i j : Fin n} {p q r : Fin n → ℝ}
  {x y z : Fin n → ℤ} {V W : Ray n} {a b t : ℝ} {X : Atlas n} {u v : Turn n}
variable {d w : Fin n → ℝ} {B T : ℝ}

def value (d p : Fin n → ℝ) := -(∑ i, p i * d i)

def box (n : ℕ) (b : ℝ) : Set (Fin n → ℝ) := Set.Icc 0 (fun _ => b)

theorem poly_closed : IsClosed (poly n) := by
  unfold poly
  rw [Set.setOf_forall]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le continuous_const (show Continuous (fun p : Fin n → ℝ => 1+lap p i) by
      unfold lap;fun_prop))

omit [NeZero n] in
theorem continuous_value (d : Fin n → ℝ) : Continuous (value d) := by
  unfold value;fun_prop

theorem min_box (hp : p ∈ poly n) (hi : p i = 0) :
    p ∈ box n ((n:ℝ)^2) := by
  have ht (k : ℕ) : p (i + Fin.ofNat n k) ≤ (k:ℝ)^2 ∧
      p (i + Fin.ofNat n k) - p (i + Fin.ofNat n k-1) ≤ (k:ℝ) := by
    induction k with
    | zero =>
      simp only [show Fin.ofNat n 0 = 0 from rfl,Nat.cast_zero,add_zero,hi]
      constructor <;> linarith only [(hp (i-1)).1]
    | succ k ih =>
      have hm := (hp (i + Fin.ofNat n k)).2
      unfold lap at hm
      have hh : Fin.ofNat n (k+1) = Fin.ofNat n k + 1 := by
        apply Fin.ext
        simp only [Fin.ofNat,Fin.val_add]
        simp [Nat.add_mod]
      rw [hh,Nat.cast_succ,← add_assoc,add_sub_cancel_right]
      constructor <;> nlinarith only [hm,ih.1,ih.2,Nat.cast_nonneg (α := ℝ) k]
  refine ⟨fun j => (hp j).1,fun j => ?_⟩
  have he : Fin.ofNat n (j-i).val = j-i := by
    apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt (j-i).isLt]
  have hh := (ht (j-i).val).1
  rw [he,add_comm,sub_add_cancel] at hh
  exact hh.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (j-i).isLt.le) 2)

theorem normalize (hp : p ∈ poly n) (d : Fin n → ℝ) (hd : 0 < ∑ i, d i) :
    ∃ q ∈ box n ((n:ℝ)^2) ∩ poly n, value d p ≤ value d q ∧
      (value d q ≤ value d p → p ∈ box n ((n:ℝ)^2)) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ p univ_nonempty
  let q := fun j => p j-p i
  have hq : q ∈ poly n := by
    intro j
    refine ⟨sub_nonneg.mpr (hi j (mem_univ _)),?_⟩
    have := (hp j).2
    unfold q lap
    unfold lap at this
    linarith only [this]
  have he : value d q = value d p + p i * (∑ j, d j) := by
    simp only [value,q,sub_mul,sum_sub_distrib,← mul_sum]
    ring
  refine ⟨q,⟨min_box hq (show q i = 0 by simp [q]),hq⟩,?_,?_⟩
  · linarith only [he,mul_nonneg (hp i).1 hd.le]
  intro ht
  apply min_box hp (i := i)
  by_contra hn
  have hpos := (hp i).1.lt_of_ne (Ne.symm hn)
  linarith only [he,ht,mul_pos hpos hd]

theorem dual_max (hd : 0 < ∑ i, d i) :
    ∃ p ∈ poly n, ∀ q ∈ poly n, value d q ≤ value d p := by
  have hz : (0 : Fin n → ℝ) ∈ box n ((n:ℝ)^2) ∩ poly n :=
    ⟨⟨le_rfl,fun _ => sq_nonneg _⟩,by simp [poly,lap]⟩
  have hc : IsCompact (box n ((n:ℝ)^2) ∩ poly n) :=
    isCompact_Icc.inter_right poly_closed
  obtain ⟨p,hp,ht⟩ := hc.exists_isMaxOn ⟨_,hz⟩ (continuous_value d).continuousOn
  refine ⟨p,hp.2,fun q hq => ?_⟩
  obtain ⟨r,hr,hu,_⟩ := normalize hq _ hd
  exact hu.trans (ht hr)

theorem dual_vertex (hd : 0 < ∑ i, d i) :
    ∃ p ∈ (poly n).extremePoints ℝ, ∀ q ∈ poly n, value d q ≤ value d p := by
  obtain ⟨m,hm,hb⟩ := dual_max hd
  let F := poly n ∩ {p | value d p = value d m}
  have hc : IsCompact F := by
    have hf : IsClosed F := poly_closed.inter (isClosed_eq (continuous_value d) continuous_const)
    refine (show IsCompact (box n ((n:ℝ)^2)) from isCompact_Icc).of_isClosed_subset hf ?_
    rintro p ⟨hp,he⟩
    obtain ⟨q,hq,_,ht⟩ := normalize hp _ hd
    exact ht ((hb _ hq.2).trans_eq (Eq.symm he))
  obtain ⟨p,hp⟩ := hc.extremePoints_nonempty ⟨m,hm,rfl⟩
  have he : value d p = value d m := hp.1.2
  refine ⟨p,⟨hp.1.1,?_⟩,fun q hq => (hb q hq).trans_eq he.symm⟩
  intro q hq r hr hs
  obtain ⟨a,b,ha,hb',hab,hp'⟩ := hs
  have hx : value d m = a*value d q + b*value d r := by
    rw [← he,← hp']
    simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
    ring
  have hq' : value d q = value d m := by
    have hpos := mul_le_mul_of_nonneg_left (hb r hr) hb'.le
    apply (hb q hq).antisymm
    apply le_of_mul_le_mul_left _ ha
    linarith only [hx,hpos,congrArg (fun x => x*value d m) hab]
  have hr' : value d r = value d m := by
    apply (hb r hr).antisymm
    apply le_of_mul_le_mul_left _ hb'
    rw [hq'] at hx
    linarith only [hx,congrArg (fun x => x*value d m) hab]
  exact hp.2 (show q ∈ F from ⟨hq,hq'⟩) (show r ∈ F from ⟨hr,hr'⟩)
    ⟨a,b,ha,hb',hab,hp'⟩

end
end Leech24.Cycles.Vertices
