import Leech24.MinimalDiagram

/-!
# The null relation and its radius-two barycenter
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {p x y z : Space} {r : ℝ} {l m : List Space}

theorem Minimal.null (hm : Minimal h p l) (hp : p ∈ Voronoi.cell h.lattice)
    (hr : 2 < q p) (hx : x ∈ l) : cross p x l = 0 := by
  have hz := hm.zero hp hr
  have hc (y) (hy : y ∈ l) : cross p y l ≤ 0 := (hm.delete hp hr hy).trans_eq hz
  refine (hc x hx).antisymm ?_
  obtain ⟨m,hd,he,hs⟩ := split_list hx
  have ht := cross_bound m (fun z hz' => hc z (hd _ hz'))
  have hh : ⟪l.sum,l.sum⟫ = l.length * (l.length * excess p) := by
    rw [real_inner_self_eq_norm_sq,← q]
    unfold cost at hz
    linarith
  conv at hh => lhs; lhs; rw [hs]
  rw [inner_add_left,← he,Nat.cast_add,Nat.cast_one] at hh
  rw [cross,← he,Nat.cast_add,Nat.cast_one]
  rw [← he,Nat.cast_add,Nat.cast_one] at ht
  linarith

def mid (l : List Space) := (l.length:ℝ)⁻¹ • l.sum

theorem mid_scale (hl : 0 < l.length) : (l.length:ℝ) • mid l = l.sum := by
  rw [mid,smul_inv_smul₀ (by exact_mod_cast hl.ne')]

def net (l m : List Space) := m.sum - (m.length:ℝ) • mid l

theorem net_cons (l m : List Space) (x : Space) :
    net l (x::m) = x - mid l + net l m := by
  rw [net,net,List.sum_cons,List.length_cons,Nat.cast_succ,add_smul,one_smul]
  abel

theorem net_full (hl : 0 < l.length) : net l l = 0 := by rw [net,mid_scale hl,sub_self]

structure Diagram (h : Golay C) (p : Space) (l : List Space) : Prop where
  hp : p ∈ Voronoi.cell h.lattice
  hr : 2 < q p
  short : Minimal h p l

theorem Diagram.len (d : Diagram h p l) : 3 ≤ l.length := low_length d.hp d.hr d.short

theorem Diagram.norm (d : Diagram h p l) : q (mid l) = excess p := by
  have hz := d.short.zero d.hp d.hr
  have hn : (l.length:ℝ) ≠ 0 := by exact_mod_cast d.short.pos.ne'
  unfold cost at hz
  have he : q l.sum = excess p * (l.length:ℝ)^2 := by linarith
  rw [mid,q_smul,he]; field_simp

theorem Diagram.pair (d : Diagram h p l) (hx : x ∈ l) : ⟪x,mid l⟫ = excess p := by
  have ht := d.short.null d.hp d.hr hx
  unfold cross at ht
  rw [mid,real_inner_smul_right,sub_eq_zero.mp ht,
    inv_mul_cancel_left₀ (show (l.length:ℝ) ≠ 0 by exact_mod_cast d.short.pos.ne')]

theorem Diagram.root (d : Diagram h p l) (hx : x ∈ l) : q (x-mid l) = 2 := by
  rw [q_sub,d.pair hx,d.norm,(contacts_mem.mp (d.short.adm x hx)).2,excess]
  ring

theorem Diagram.orth (d : Diagram h p l) (hx : x ∈ l) : ⟪x-mid l,mid l⟫ = 0 := by
  rw [inner_sub_left,d.pair hx,real_inner_self_eq_norm_sq,← q,d.norm,sub_self]

theorem Diagram.net_orth (d : Diagram h p l) (hm : m ⊆ l) : ⟪net l m,mid l⟫ = 0 := by
  induction m with
  | nil => simp [net]
  | cons x m ih =>
    rw [net_cons,inner_add_left,d.orth (hm List.mem_cons_self),
      ih (fun _ hx => hm (List.mem_cons_of_mem _ hx)),zero_add]

theorem Diagram.net_norm (d : Diagram h p l) (hm : m ⊆ l) : q (net l m) = 2*cost p m := by
  have he := d.net_orth hm
  have hh : m.sum = net l m + (m.length:ℝ) • mid l := by rw [net,sub_add_cancel]
  rw [cost,hh,q_add,q_smul,real_inner_smul_right,he,d.norm]
  ring

end
end Leech24.Cover
