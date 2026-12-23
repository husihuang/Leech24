import Leech24.DiagramCenter

/-!
# A chain of roots in every intermediate residue class
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {p x y z : Space} {r : ℝ} {l m : List Space}

theorem net_pair (x : Space) (l : List Space) (hm : ∀ z ∈ m, 0 ≤ ⟪z-mid l,x⟫) :
    0 ≤ ⟪net l m,x⟫ := by
  induction m with
  | nil => simp [net]
  | cons z m ih =>
    rw [net_cons,inner_add_left]
    exact add_nonneg (hm _ List.mem_cons_self) (ih (fun _ ht => hm _ (List.mem_cons_of_mem _ ht)))

theorem net_vanish (hl : 0 < l.length) (ha : ∀ z ∈ l, 0 ≤ ⟪z-mid l,x⟫)
    (hz : z ∈ l) : ⟪z-mid l,x⟫ = 0 := by
  obtain ⟨m,hm,he,hs⟩ := split_list hz
  have h₁ := net_pair x l (m := m) (fun _ hy => ha _ (hm _ hy))
  have h₂ : net l l = net l (z::m) := by rw [net,net,List.sum_cons,List.length_cons,he,hs]
  rw [net_full hl,net_cons] at h₂
  have h₃ := congrArg (fun t => ⟪t,x⟫) h₂
  simp only [inner_add_left,inner_zero_left] at h₃
  linarith [ha z hz]

theorem net_negative (hl : 0 < l.length) (hm : m ⊆ l)
    (hn : q (net l m) = 2) : ∃ z ∈ l, ⟪z-mid l,net l m⟫ < 0 := by
  by_contra! ht
  have h₁ : ∀ z ∈ m, 0 ≤ ⟪z-mid l,-net l m⟫ := by
    intro z hz
    rw [inner_neg_right,net_vanish hl ht (hm hz)]; simp
  have h₂ := net_pair _ _ h₁
  rw [inner_neg_right,real_inner_self_eq_norm_sq,← q,hn] at h₂
  norm_num at h₂

theorem Diagram.step (d : Diagram h p l) (hm : m ⊆ l)
    (ht : 0 < m.length) (hu : m.length < l.length)
    (hq : q (net l m) < 4) : q (net l m) = 2 := by
  have ha : admissible h p m := fun _ hx => d.short.adm _ (hm hx)
  have hl := d.short.smaller m ht hu ha
  obtain ⟨n,hn⟩ := cost_int d.hp d.hr ha
  rw [d.net_norm hm,hn] at hq ⊢
  rw [hn] at hl
  have h₁ : 0 < n := by exact_mod_cast hl
  have h₂ : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by linarith)
  rw [show n = 1 by omega]
  norm_num

theorem Diagram.chain (d : Diagram h p l) (k : ℕ) (hk : 0 < k) (hu : k < l.length) :
    ∃ m : List Space, m ⊆ l ∧ m.length = k ∧ q (net l m) = 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k = 0
    · subst k
      obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos d.short.pos
      exact ⟨[z],by simpa using hz,rfl,by rw [net_cons]; simpa [net] using d.root hz⟩
    obtain ⟨m,hm,hh,hq⟩ := ih (by omega) (by omega)
    obtain ⟨z,hz,ha⟩ := net_negative d.short.pos hm hq
    have hv : z::m ⊆ l := List.cons_subset.mpr ⟨hz,hm⟩
    refine ⟨z::m,hv,by simp [hh],d.step hv (by simp) (by simpa [hh] using hu) ?_⟩
    rw [net_cons,q_add,d.root hz,hq]
    linarith

end
end Leech24.Cover
