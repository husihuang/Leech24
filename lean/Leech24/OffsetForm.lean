import Leech24.ContactDistance

/-!
# A half-integral normalization of the affine Gram form
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {p x y z : Space} {r : ℝ} {l m : List Space}

def excess (p : Space) := q p - 2

def admissible (h : Golay C) (p : Space) (l : List Space) :=
  ∀ x ∈ l, x ∈ contacts h.lattice p

def cross (p x : Space) (l : List Space) :=
  ⟪x,l.sum⟫ - l.length * excess p

def cost (p : Space) (l : List Space) :=
  (q l.sum - excess p * l.length^2) / 2

theorem split_list (hx : x ∈ l) :
    ∃ m : List Space, (∀ y ∈ m, y ∈ l) ∧ m.length+1 = l.length ∧ l.sum = x + m.sum := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  refine ⟨a++b,fun _ hy => ?_,?_,?_⟩
  · simp only [List.mem_append,List.mem_cons] at hy ⊢
    tauto
  · simp only [List.length_append,List.length_cons]; omega
  · rw [List.sum_append,List.sum_cons,List.sum_append]; abel

theorem admissible_cons : admissible h p (x::l) ↔ x ∈ contacts h.lattice p ∧ admissible h p l := by
  simp [admissible]

theorem cross_cons (p x y : Space) (l : List Space) :
    cross p x (y::l) = ⟪x,y⟫ - excess p + cross p x l := by
  simp only [cross,List.sum_cons,inner_add_right,List.length_cons,Nat.cast_succ]
  ring

theorem cross_one (hx : x ∈ contacts h.lattice p) :
    ⟪x,x⟫ - excess p = 2 := by
  rw [real_inner_self_eq_norm_sq,← q,(contacts_mem.mp hx).2,excess]; ring

theorem cost_cons (hx : x ∈ contacts h.lattice p) (l : List Space) :
    cost p (x::l) = 1 + cross p x l + cost p l := by
  simp only [cost,cross,List.sum_cons,q_add,(contacts_mem.mp hx).2,excess,
    List.length_cons,Nat.cast_succ]
  ring

theorem shifted_products (hp : p ∈ Voronoi.cell h.lattice) (hr : 2 < q p)
    (hx : x ∈ contacts h.lattice p) (hy : y ∈ contacts h.lattice p) :
    integral (⟪x,y⟫ - excess p) ∧ -1 ≤ ⟪x,y⟫ - excess p := by
  by_cases he : x = y
  · subst y; rw [cross_one hx]
    exact ⟨⟨2,by norm_num⟩,by norm_num⟩
  have ht := contact_distance hp hr hx hy he
  rw [q_sub,(contacts_mem.mp hx).2,(contacts_mem.mp hy).2] at ht
  unfold excess
  rcases ht with hh|hh
  · exact ⟨⟨0,by push_cast; linarith⟩,by linarith⟩
  exact ⟨⟨-1,by push_cast; linarith⟩,by linarith⟩

theorem cross_int (hp : p ∈ Voronoi.cell h.lattice) (hr : 2 < q p)
    (hx : x ∈ contacts h.lattice p) (ha : admissible h p l) :
    integral (cross p x l) := by
  induction l with
  | nil => exact ⟨0,by simp [cross]⟩
  | cons y l ih =>
    obtain ⟨hy,ha⟩ := admissible_cons.mp ha
    rw [cross_cons]
    exact (shifted_products hp hr hx hy).1.add (ih ha)

theorem cost_int (hp : p ∈ Voronoi.cell h.lattice) (hr : 2 < q p)
    (ha : admissible h p l) : integral (cost p l) := by
  induction l with
  | nil => exact ⟨0,by simp [cost]⟩
  | cons x l ih =>
    obtain ⟨hx,ha⟩ := admissible_cons.mp ha
    rw [cost_cons hx]
    have hu : integral 1 := ⟨1,by simp⟩
    exact (hu.add (cross_int hp hr hx ha)).add (ih ha)

theorem cross_bound (m : List Space) (hv : ∀ z ∈ m, cross p z l ≤ r) :
    ⟪m.sum,l.sum⟫ - m.length * (l.length * excess p) ≤ m.length*r := by
  induction m with
  | nil => simp
  | cons z m ih =>
    have hz := hv z List.mem_cons_self
    have hm := ih (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
    unfold cross at hz
    rw [List.sum_cons,inner_add_left,List.length_cons,Nat.cast_succ]
    linarith

end
end Leech24.Cover
