import Leech24.Lines
import Mathlib.Tactic.Module

/-!
# Four distinct lines in a parity class

We use the original lattice coordinates throughout the switch.
Thus the deviation is q(v) − 8, eight times the deviation in the
rescaled coordinates of Section 2.2. The gap is g = 8σ.
-/
namespace Leech24.Switch
noncomputable section
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {a b c d : V} {g : ℝ}

structure Quad (V : Type*) where
  a : V
  b : V
  c : V
  d : V

def δ (a : V) := q a - 8

def cross (a b : V) := 2 * ⟪a,b⟫

def Gap (L : Submodule ℤ V) (g : ℝ) :=
  ∀ a ∈ L, δ a ≤ -g ∨ g ≤ δ a

def twiceNonzero (L : Submodule ℤ V) (a : V) :=
  ∃ x ∈ L, x ≠ 0 ∧ a = x+x

structure Bond (L : Submodule ℤ V) (a b : V) : Prop where
  left : a ∈ L
  right : b ∈ L
  same : SameClass L a b
  ne : pair a ≠ pair b

namespace Bond

omit [InnerProductSpace ℝ V] in
theorem symm (h : Bond L a b) : Bond L b a :=
  ⟨h.right,h.left,h.same.symm,h.ne.symm⟩

omit [InnerProductSpace ℝ V] in
theorem neg_right (h : Bond L a b) : Bond L a (-b) :=
  ⟨h.left,L.neg_mem h.right,h.same.neg h.right,by rw [pair_neg]; exact h.ne⟩

omit [InnerProductSpace ℝ V] in
theorem neg_left (h : Bond L a b) : Bond L (-a) b := h.symm.neg_right.symm

omit [InnerProductSpace ℝ V] in
theorem minus (h : Bond L a b) : twiceNonzero L (a-b) := by
  obtain ⟨x,hx,he⟩ := h.same
  exact ⟨x,hx,fun hz => h.ne (pair_eq.mpr (.inl (sub_eq_zero.mp (by rw [he,hz,add_zero])))),he⟩

omit [InnerProductSpace ℝ V] in
theorem plus (h : Bond L a b) : twiceNonzero L (a+b) := by
  simpa only [sub_neg_eq_add] using h.neg_right.minus

theorem of_both (h₁ : twiceNonzero L (a+b)) (h₂ : twiceNonzero L (a-b)) : Bond L a b := by
  obtain ⟨x,hx,hx₀,he⟩ := h₁
  obtain ⟨y,hy,hy₀,hf⟩ := h₂
  have ha : a = x+y := by
    have ht : (2 : ℝ) • a = (2 : ℝ) • (x+y) := by
      rw [two_smul, two_smul, show a+a = (a+b)+(a-b) by abel, he, hf]
      abel
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) ht
  have hb : b = x-y := by
    calc
      b = (a+b)-a := by abel
      _ = x-y := by rw [he,ha]; abel
  refine ⟨ha.symm ▸ L.add_mem hx hy, hb.symm ▸ L.sub_mem hx hy, ⟨y,hy,hf⟩, ?_⟩
  intro h
  rcases pair_eq.mp h with h | h
  · have hz := q_double y
    rw [← hf,h,sub_self,q_zero] at hz
    linarith [q_pos hy₀]
  · have hz := q_double x
    rw [← he,h,neg_add_cancel,q_zero] at hz
    linarith [q_pos hx₀]

theorem bounds (h : Bond L a b) (hm : MinSq (L : Set V) 4) :
    |cross a b| ≤ δ a + δ b := by
  have hne := not_or.mp (mt pair_eq.mpr h.ne)
  obtain ⟨h₁,h₂⟩ := parity_two_sided hm h.right h.same hne.1 hne.2
  rw [q_sub] at h₁
  rw [q_add] at h₂
  unfold cross δ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sum_ge (h : Bond L a b) (hm : MinSq (L : Set V) 4) : 0 ≤ δ a + δ b :=
  (abs_nonneg _).trans (h.bounds hm)

end Bond

namespace Quad
variable {x : Quad V}

structure Good (L : Submodule ℤ V) (x : Quad V) : Prop where
  ab : Bond L x.a x.b
  ac : Bond L x.a x.c
  ad : Bond L x.a x.d
  bc : Bond L x.b x.c
  bd : Bond L x.b x.d
  cd : Bond L x.c x.d

def total (x : Quad V) := δ x.a + δ x.b + δ x.c + δ x.d

def positive (g : ℝ) (x : Quad V) :=
  g ≤ δ x.a ∧ g ≤ δ x.b ∧ g ≤ δ x.c ∧ g ≤ δ x.d

def deep (g : ℝ) (x : Quad V) :=
  δ x.a ≤ -2*g ∨ δ x.b ≤ -2*g ∨ δ x.c ≤ -2*g ∨ δ x.d ≤ -2*g

def shallow (g : ℝ) (x : Quad V) :=
  -2*g < δ x.a ∧ δ x.a ≤ -g ∧ g ≤ δ x.b ∧ g ≤ δ x.c ∧ g ≤ δ x.d

def labels (x : Quad V) : Set (Set V) := {pair x.a, pair x.b, pair x.c, pair x.d}

omit [InnerProductSpace ℝ V] in
@[simp] theorem delta_neg (a : V) : δ (-a) = δ a := by simp [δ]

omit [InnerProductSpace ℝ V] in
theorem positive.total_ge (hp : positive g x) : 4*g ≤ total x := by
  obtain ⟨ha,hb,hc,hd⟩ := hp
  unfold total
  linarith

theorem Good.depth_bound (h : Good L x) (hm : MinSq (L : Set V) 4) :
    -δ x.a ≤ total x / 2 ∧ -δ x.b ≤ total x / 2 ∧
    -δ x.c ≤ total x / 2 ∧ -δ x.d ≤ total x / 2 := by
  unfold total
  have hab := h.ab.sum_ge hm
  have hac := h.ac.sum_ge hm
  have had := h.ad.sum_ge hm
  have hbc := h.bc.sum_ge hm
  have hbd := h.bd.sum_ge hm
  have hcd := h.cd.sum_ge hm
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end Quad

end
end Leech24.Switch
