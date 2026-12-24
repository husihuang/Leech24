import Leech24.SelectedSum

/-!
# Equal weight on all tied shortest lines in one parity class
-/
namespace Leech24.Selection
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {L E : Submodule ℤ Space} {v w x y : Space}

def tied (L : Submodule ℤ Space) (v : Space) :=
  {x ∈ paritySet L v | q x = q (pick L v)}

def multiplicity (L : Submodule ℤ Space) (v : Space) :=
  Nat.card (↥(lines (tied L v)))

def shared (L : Submodule ℤ Space) (x : Space) : ℝ :=
  if SameClass L x 0 then 0
  else if q x = q (pick L x) then 1 / (multiplicity L x:ℝ) else 0

theorem tied_eq (h : SameClass L v x) : tied L v = tied L x := by
  have he : paritySet L v = paritySet L x := by
    ext y
    exact ⟨fun a => ⟨a.1,h.symm.trans a.2⟩,fun a => ⟨a.1,h.trans a.2⟩⟩
  rw [tied,tied,he,pick_eq h]

theorem shared_zero (h : SameClass L v 0) : shared L v = 0 := if_pos h

theorem shared_on (hx : x ∈ paritySet L v) (hn : ¬SameClass L v 0) :
    shared L x = if x ∈ tied L v then 1/(multiplicity L v:ℝ) else 0 := by
  rw [shared,if_neg (fun hh => hn (hx.2.trans hh)),← pick_eq hx.2,
    multiplicity,multiplicity,← tied_eq hx.2]
  simp only [tied,Set.mem_setOf_eq,hx,true_and]

theorem tied_neg (hx : x ∈ tied L v) : -x ∈ tied L v :=
  ⟨⟨L.neg_mem hx.1.1,hx.1.2.neg hx.1.1⟩,(q_neg x).trans hx.2⟩

theorem tied_size (hn : ¬SameClass L v 0) :
    Nat.card (↥(tied L v)) = multiplicity L v * 2 := by
  refine signed_card (fun _ hx => tied_neg hx) ?_
  intro x hx
  apply ne_neg
  intro he
  exact hn (he ▸ hx.1.2)

variable [DiscreteTopology L]

theorem tied_finite (L : Submodule ℤ Space) [DiscreteTopology L] (v : Space) :
    (tied L v).Finite :=
  (class_finite (L := L) v (q (pick L v))).subset fun _ hx => ⟨hx.1,hx.2.le⟩

theorem multiplicity_pos (hv : v ∈ L) (hn : ¬SameClass L v 0) : 0 < multiplicity L v := by
  letI := (tied_finite L v).fintype
  haveI : Nonempty (tied L v) := ⟨⟨pick L v,(pick_min hv).1,rfl⟩⟩
  have ht : 0 < Nat.card (↥(tied L v)) := Nat.card_pos
  rw [tied_size hn] at ht
  omega

theorem shared_range (hx : x ∈ L) : shared L x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hn : SameClass L x 0
  · rw [shared_zero hn];exact ⟨le_rfl,zero_le_one⟩
  have hp : (1:ℝ) ≤ multiplicity L x := by exact_mod_cast multiplicity_pos hx hn
  rw [shared,if_neg hn]
  split
  · exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hp |>.trans_eq (by norm_num)⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem shared_class (hv : v ∈ L) (hn : ¬SameClass L v 0) :
    HasSum (fun u : paritySet L v => shared L u.val) 2 := by
  letI := (tied_finite L v).fintype
  let g : tied L v → paritySet L v := fun x => ⟨x.val,x.property.1⟩
  have hi : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg (fun a : paritySet L v => a.val) h)
  rw [← hi.hasSum_iff]
  · have hh := hasSum_fintype (fun _ : tied L v => 1/(multiplicity L v:ℝ))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      tied_size hn] at hh
    have hp : (multiplicity L v:ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos hv hn).ne'
    have he : ((multiplicity L v*2:ℕ):ℝ) * (1/(multiplicity L v:ℝ)) = 2 := by
      push_cast
      field_simp
    rw [he] at hh
    apply hh.congr_fun
    exact fun u => (shared_on u.property.1 hn).trans (if_pos u.property)
  intro u h
  exact (shared_on u.property hn).trans (if_neg (fun he => h ⟨⟨_,he⟩,rfl⟩))

theorem radial_class (hv : v ∈ L) (hn : ¬SameClass L v 0) (F : ℝ → ℝ) :
    HasSum (fun u : paritySet L v => shared L u.val * F (q u.val)) (2*F (q (pick L v))) ∧
    HasSum (fun u : paritySet L v => mark L u.val * F (q u.val)) (2*F (q (pick L v))) := by
  constructor
  · apply ((shared_class hv hn).mul_right (F (q (pick L v)))).congr_fun
    intro u
    by_cases hh : u.val ∈ tied L v
    · rw [hh.2]
    rw [shared_on u.property hn,if_neg hh,zero_mul,zero_mul]
  apply ((class_sum hv hn).mul_right (F (q (pick L v)))).congr_fun
  intro u
  rw [mark_pair u.property.2 hn]
  split
  next h =>
    rcases h with h|h
    · rw [h]
    rw [h,q_neg]
  simp

end
end Leech24.Selection
