import Leech24.OffsetForm

/-!
# Building a minimal nonpositive integral combination by a greedy walk
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {p x y z : Space} {r : ℝ} {l m : List Space}

theorem balanced_list (hp : p ∈ Voronoi.cell h.lattice)
    (hc : CoversSq (h.lattice : Set Space) (q p)) (n : ℕ) :
    ∃ l : List Space, l.length = n ∧ admissible h p l ∧ q l.sum ≤ n * q p := by
  induction n with
  | zero => exact ⟨[],by simp,by simp [admissible],by simp⟩
  | succ n ih =>
    obtain ⟨l,hl,ha,ht⟩ := ih
    obtain ⟨z,hz,hh⟩ := contact_step hp hc l.sum
    refine ⟨z::l,by simp [hl],admissible_cons.mpr ⟨hz,ha⟩,?_⟩
    rw [List.sum_cons,q_add,(contacts_mem.mp hz).2,Nat.cast_succ]
    linarith

def Witness (h : Golay C) (p : Space) (n : ℕ) :=
  0 < n ∧ ∃ l : List Space, l.length = n ∧ admissible h p l ∧ cost p l ≤ 0

theorem witness (hp : p ∈ Voronoi.cell h.lattice)
    (hc : CoversSq (h.lattice : Set Space) (q p)) (hr : 2 < q p) :
    ∃ n, Witness h p n := by
  have hd : 0 < excess p := sub_pos.mpr hr
  obtain ⟨n,hn⟩ := exists_nat_gt (q p / excess p)
  have hn' : 0 < (n:ℝ) := (div_nonneg (q_nonneg p) hd.le).trans_lt hn
  obtain ⟨l,hl,ha,ht⟩ := balanced_list hp hc n
  refine ⟨n,by exact_mod_cast hn',l,hl,ha,?_⟩
  rw [cost,hl]
  have hh := mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mp hn) hn'
  linarith

structure Minimal (h : Golay C) (p : Space) (l : List Space) : Prop where
  pos : 0 < l.length
  adm : admissible h p l
  low : cost p l ≤ 0
  smaller : ∀ m : List Space, 0 < m.length → m.length < l.length → admissible h p m →
    0 < cost p m

theorem exists_minimal (hp : p ∈ Voronoi.cell h.lattice)
    (hc : CoversSq (h.lattice : Set Space) (q p)) (hr : 2 < q p) :
    ∃ l, Minimal h p l := by
  have hw := witness hp hc hr
  obtain ⟨hn,l,hl,ha,ht⟩ := Nat.find_spec hw
  refine ⟨l,by omega,ha,ht,fun m hm hh hma => ?_⟩
  exact lt_of_not_ge fun hc => Nat.find_min hw (hh.trans_eq hl) ⟨hm,m,rfl,hma,hc⟩

theorem low_length (hp : p ∈ Voronoi.cell h.lattice) (hr : 2 < q p)
    (hm : Minimal h p l) : 3 ≤ l.length := by
  have ht := hm.low
  have ha := hm.adm
  have hn := hm.pos
  match l with
  | [] => simp at hn
  | [x] =>
    rw [cost_cons (admissible_cons.mp ha).1] at ht
    norm_num [cross,cost] at ht
  | [x,y] =>
    obtain ⟨hx,hy⟩ := admissible_cons.mp ha
    have hv := (admissible_cons.mp hy).1
    rw [cost_cons hx,cost_cons hv,cross_cons] at ht
    have hg := (shifted_products hp hr hx hv).2
    simp [cross,cost] at ht
    linarith
  | _::_::_::_ => simp

theorem Minimal.delete (hm : Minimal h p l) (hp : p ∈ Voronoi.cell h.lattice)
    (hr : 2 < q p) (hx : x ∈ l) : cross p x l ≤ cost p l := by
  obtain ⟨m,hd,he,hs⟩ := split_list hx
  have ha : admissible h p m := fun z hz => hm.adm z (hd _ hz)
  have hn := low_length hp hr hm
  have ht := hm.smaller m (by omega) (by omega) ha
  obtain ⟨k,hk⟩ := cost_int hp hr ha
  have hu : 1 ≤ cost p m := by
    rw [hk] at ht ⊢
    have hh : 0 < k := by exact_mod_cast ht
    exact_mod_cast (show 1 ≤ k by omega)
  have hv := hm.adm _ hx
  have hh : cost p l = cost p (x::m) := by
    rw [cost,cost,List.sum_cons,List.length_cons,hs,he]
  have hc : cross p x l = cross p x (x::m) := by
    rw [cross,cross,List.sum_cons,List.length_cons,hs,he]
  rw [hh,hc,cost_cons hv,cross_cons,cross_one hv]
  linarith

theorem Minimal.zero (hm : Minimal h p l) (hp : p ∈ Voronoi.cell h.lattice) (hr : 2 < q p) :
    cost p l = 0 := by
  have hh := cross_bound l (fun _ hx => hm.delete hp hr hx)
  rw [real_inner_self_eq_norm_sq,← q] at hh
  have hl : (3:ℝ) ≤ l.length := by exact_mod_cast low_length hp hr hm
  have ht : 2*cost p l ≤ l.length*cost p l := by
    conv => lhs; unfold cost
    linarith
  nlinarith [hm.low]

end
end Leech24.Cover
