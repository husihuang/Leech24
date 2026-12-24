import Leech24.CycleVertex

/-!
# A finite antichain test suffices for completeness in both directions
-/
namespace Leech24.Cycles.Vertices
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Finset
variable {n : ℕ} [NeZero n] {i j : Fin n} {p q r : Fin n → ℝ}
  {x y z : Fin n → ℤ} {V W : Ray n} {a b t : ℝ} {X : Atlas n} {u v : Turn n}

def Minimal (V : Ray n) := ∀ W : Ray n, W.Feasible → 0 < W.a →
  W.active ⊆ V.active → V.active ⊆ W.active

theorem active_sub (V : Ray n) (h : W.Feasible) (ht : 0 ≤ t) :
    (V.sub W t).active ⊆ V.active := by
  intro k hk
  rw [Ray.mem_active,Ray.sub_coord] at hk
  exact Ray.mem_active.mpr ((mul_nonneg ht (Ray.coord_nn h k)).trans_lt (sub_pos.mp hk))

theorem equal_of_minimal (hv : V.Feasible) (hw : W.Feasible) (ha : 0 < V.a) (hb : V.a = W.a)
    (hm : Minimal V) (hz : ∃ i, V.p i = 0) (hs : W.active ⊆ V.active) : W = V := by
  obtain ⟨t,ht,hf,hl⟩ := Ray.step hv (ha.trans_eq hb) hw hs
  have h₀ : (V.sub W t).a = 0 := by
    rcases hf.level.eq_or_lt with h|h
    · exact h.symm
    exact False.elim (hl.not_ge (card_le_card (hm _ hf h (active_sub V hw ht.le))))
  have ht1 : t = 1 := by
    change V.a-t*W.a = 0 at h₀
    rw [← hb] at h₀
    apply mul_right_cancel₀ ha.ne'
    linarith
  subst t
  obtain ⟨i,hi⟩ := hz
  have hzero : (V.sub W 1).p i = 0 := by
    apply le_antisymm _ (hf.1 i)
    change V.p i - 1*W.p i ≤ 0
    linarith only [hi,hw.1 i]
  have hp : W.p = V.p := by
    funext j
    have he : (V.sub W 1).p j = 0 :=
      (hf.constant h₀ j).trans ((hf.constant h₀ i).symm.trans hzero)
    change V.p j - 1*W.p j = 0 at he
    linarith
  cases V
  cases W
  simp only [Ray.mk.injEq] at *
  exact ⟨hb.symm,hp⟩

/-- A possible support of x rotated by u is included in the support of y
rotated by v. The two families of bits correspond to p and 1 + Gp. -/
def Below (x : Fin n → ℤ) (u : Turn n) (y : Fin n → ℤ) (v : Turn n) :=
  ∀ i, (0 < x (turn u i) → 0 < y (turn v i)) ∧
    (0 < 12 + lapZ x (turn u i) → 0 < 12 + lapZ y (turn v i))

instance (x y : Fin n → ℤ) (u v : Turn n) : Decidable (Below x u y v) := by
  unfold Below; infer_instance

theorem below_iff : Below x u y v ↔
    (codeRay (x ∘ turn u)).active ⊆ (codeRay (y ∘ turn v)).active := by
  have hp (z : Fin n → ℤ) (t : Turn n) (i : Fin n) :
      (false,i) ∈ (codeRay (z ∘ turn t)).active ↔ 0 < z (turn t i) := by
    rw [Ray.mem_active]
    change 0 < (z (turn t i):ℝ) ↔ _
    norm_cast
  have hu (z : Fin n → ℤ) (t : Turn n) (i : Fin n) :
      (true,i) ∈ (codeRay (z ∘ turn t)).active ↔ 0 < 12+lapZ z (turn t i) := by
    rw [Ray.mem_active]
    change 0 < (codeRay (z ∘ turn t)).u i ↔ _
    rw [← row_level]
    norm_cast
  constructor
  · rintro h ⟨b,i⟩
    cases b
    · rw [hp,hp];exact (h i).1
    rw [hu,hu];exact (h i).2
  intro h i
  exact ⟨fun hs => (hp y v i).mp (h ((hp x u i).mpr hs)),
    fun hs => (hu y v i).mp (h ((hu x u i).mpr hs))⟩

omit [NeZero n] in
theorem in_turns (v : Turn n) : v ∈ turns n := by
  rcases v with ⟨i,_|_⟩ <;> simp [turns]

theorem compose_turn (u v : Turn n) : ∃ w, ∀ i, turn w (turn v i) = turn u i := by
  rcases u with ⟨a,_|_⟩ <;> rcases v with ⟨b,_|_⟩
  · exact ⟨(a-b,false),fun i => by simp [turn];abel⟩
  · exact ⟨(a+b,true),fun i => by simp [turn];abel⟩
  · exact ⟨(a+b,true),fun i => by simp [turn];abel⟩
  exact ⟨(a-b,false),fun i => by simp [turn]⟩

theorem turn_id (i : Fin n) : turn (0,false) i = i := by simp [turn]

def Antichain (X : Atlas n) :=
  ∀ x ∈ X.rays, ∀ y ∈ X.rays, ∀ w ∈ turns n, Below x w y (0,false) →
    ∀ i, x i = y i ∧ x (turn w i) = y i

def Vanishes (X : Atlas n) := ∀ x ∈ X.rays, ∃ i, x i = 0

instance (X : Atlas n) : Decidable (Antichain X) := by unfold Antichain;infer_instance
instance (X : Atlas n) : Decidable (Vanishes X) := by unfold Vanishes;infer_instance

theorem rigid (h : Antichain X) (hx : x ∈ X.rays) (hy : y ∈ X.rays)
    (hs : (codeRay (x ∘ turn u)).active ⊆ (codeRay (y ∘ turn v)).active) :
    x = y ∧ x ∘ turn u = y ∘ turn v := by
  obtain ⟨w,hw⟩ := compose_turn u v
  have hb : Below x w y (0,false) := by
    intro i
    obtain ⟨i,rfl⟩ := (turn_bij v).2 i
    rw [turn_id,hw]
    exact below_iff.mpr hs i
  have he := h x hx y hy w (in_turns w) hb
  refine ⟨funext fun i => (he i).1,?_⟩
  funext i
  simpa only [Function.comp_apply,hw] using (he (turn v i)).2

end
end Leech24.Cycles.Vertices
