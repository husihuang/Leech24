import Leech24.CycleCompact

/-!
# Attainment on both sides of the duality formula (C3)
-/
namespace Leech24.Cycles.Vertices
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Finset
variable {n : ℕ} [NeZero n] {i j : Fin n} {p q r : Fin n → ℝ}
  {x y z : Fin n → ℤ} {V W : Ray n} {a b t : ℝ} {X : Atlas n} {u v : Turn n}
variable {d w : Fin n → ℝ} {B T : ℝ}

def primal (d : Fin n → ℝ) := {w | ∀ i, 0 ≤ w i ∧ lap w i ≤ d i}

def mass (w : Fin n → ℝ) := ∑ i, w i

theorem primal_closed (d : Fin n → ℝ) : IsClosed (primal d) := by
  unfold primal
  rw [Set.setOf_forall]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (show Continuous (fun p : Fin n → ℝ => lap p i) by unfold lap;fun_prop) continuous_const)

theorem weak_duality (hw : w ∈ primal d) (hp : p ∈ poly n) : value d p ≤ mass w := by
  have hq : (∑ i, p i * lap w i) ≤ ∑ i, p i * d i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i).2 (hp i).1
  have ht : 0 ≤ ∑ i, (1 + lap p i)*w i :=
    sum_nonneg fun i _ => mul_nonneg (hp i).2 (hw i).1
  rw [lap_adj] at hq
  simp only [add_mul,one_mul,sum_add_distrib] at ht
  unfold value mass
  linarith only [ht,hq]

theorem approach (hd : 0 < ∑ i, d i) (hv : ∀ q ∈ poly n, value d q ≤ T) (hb : T < B) :
    ∃ w ∈ primal d, (∀ i, lap w i < d i) ∧ mass w < B := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : (n:ℝ)*(B/n) = B := mul_div_cancel₀ B hn.ne'
  have hs : StrictSolution d (B/n) := by
    apply Ray.primal hd
    intro V hf ha
    refine ⟨V,hf,ha,Subset.rfl,?_⟩
    let q := fun i => V.p i / V.a
    have hq : q ∈ poly n := by
      intro i
      refine ⟨div_nonneg (hf.1 i) ha.le,?_⟩
      have ht : 1+lap q i = V.u i / V.a := by
        simp only [q,lap,Ray.u]
        field_simp
      rw [ht]
      exact div_nonneg (hf.2 i) ha.le
    have ht := (hv q hq).trans_lt hb
    have hx : value d q = -(∑ i, V.p i*d i) / V.a := by
      simp only [value,q,div_mul_eq_mul_div,← sum_div,neg_div]
    rw [hx,div_lt_iff₀ ha] at ht
    rw [Ray.price,he]
    linarith only [ht]
  obtain ⟨w,hw,hl,hs⟩ := hs
  exact ⟨w,fun i => ⟨hw i,(hl i).le⟩,hl,hs.trans_eq he⟩

theorem mass_box (hw : w ∈ primal d) (hs : mass w ≤ B) : w ∈ box n B :=
  ⟨fun i => (hw i).1,fun i =>
    (single_le_sum (f := w) (fun j _ => (hw j).1) (mem_univ i)).trans hs⟩

theorem attain (hd : 0 < ∑ i, d i) (hp : p ∈ poly n)
    (hv : ∀ q ∈ poly n, value d q ≤ value d p) :
    ∃ w ∈ primal d, mass w = value d p := by
  let K := value d p + 1
  obtain ⟨u,hu,_,ht⟩ := approach hd hv (show value d p < K by unfold K;linarith)
  have hc : IsCompact (box n K ∩ primal d) := isCompact_Icc.inter_right (primal_closed d)
  have hh : Continuous (@mass n) := by unfold mass;fun_prop
  obtain ⟨w,hw,he⟩ := hc.exists_isMinOn ⟨u,mass_box hu ht.le,hu⟩ hh.continuousOn
  refine ⟨w,hw.2,le_antisymm ?_ (weak_duality hw.2 hp)⟩
  by_contra! hn
  obtain ⟨v,hv',_,hv''⟩ := approach hd hv hn
  have hw' : mass w < K := (he (show u ∈ box n K ∩ primal d from ⟨mass_box hu ht.le,hu⟩)).trans_lt ht
  exact hv''.not_ge (he (show v ∈ box n K ∩ primal d from ⟨mass_box hv' (hv''.trans hw').le,hv'⟩))

theorem equation_C3 (hd : 0 < ∑ i, d i) :
    ∃ τ : ℝ,
      IsLeast {t | ∃ w ∈ primal d, (∑ i, w i) / (n:ℝ) = t} τ ∧
      IsGreatest {t | ∃ p ∈ poly n, -(∑ i, p i*d i) / (n:ℝ) = t} τ ∧
      (∃ p ∈ (poly n).extremePoints ℝ, -(∑ i, p i*d i) / (n:ℝ) = τ) ∧
      ∀ B : ℝ, τ < B → StrictSolution d B := by
  obtain ⟨p,hp,hv⟩ := dual_vertex hd
  obtain ⟨w,hw,he⟩ := attain hd hp.1 hv
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨value d p / n,⟨⟨w,hw,congrArg (fun x => x/(n:ℝ)) he⟩,?_⟩,
    ⟨⟨p,hp.1,rfl⟩,?_⟩,⟨p,hp,rfl⟩,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact div_le_div_of_nonneg_right (weak_duality hv hp.1) hn.le
  · rintro _ ⟨q,hq,rfl⟩
    exact div_le_div_of_nonneg_right (hv _ hq) hn.le
  intro B hB
  obtain ⟨v,hv',hl,ht⟩ := approach hd hv ((div_lt_iff₀ hn).mp hB)
  exact ⟨v,fun i => (hv' i).1,hl,by rw [mul_comm];exact ht⟩

end
end Leech24.Cycles.Vertices
