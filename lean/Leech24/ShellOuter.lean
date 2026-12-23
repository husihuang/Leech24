import Leech24.ShellOctads

/-!
# Lower bound for the first shell, III. One enlarged odd coordinate
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Shell
open Real
variable {C : BCode} {s t : Finset Ax} {c d : Word} {i j : Ax} {x y : Space}

def pick (c : Word) (i : Ax) : ZVec := (2*bits c i-1) • unitZ i

def enlarged (c : Word) (i : Ax) := quarter c + iv (pick c i)

theorem enlarged_norm (c : Word) (i : Ax) : q (enlarged c i) = 2 := by
  have he (j : Ax) : enlarged c i j ^ 2 =
      quarter c j ^ 2 + (if i = j then (1:ℝ)/2 else 0) := by
    by_cases h : i = j
    · subst j
      rcases bits_cases c i with h|h <;>
        norm_num [enlarged,quarter_at,iv_at,pick,unitZ,Pi.single_apply,h]
    · simp [enlarged,iv_at,pick,unitZ,h,Ne.symm h]
  rw [q_coord,Finset.sum_congr rfl (fun j _ => he j),Finset.sum_add_distrib,← q_coord,
    quarter_norm]
  norm_num

theorem enlarged_eq (c : Word) (i : Ax) : enlarged c i =
    quarter 0 + half c + iv (pick c i - bits c) := by
  rw [enlarged,quarter,quarter,map_sub,half_zero,← half_double]
  abel

theorem pick_inj (c : Word) : Function.Injective (pick c) := by
  intro i j he
  by_contra hn
  have hh := congrFun he i
  rcases bits_cases c i with h|h <;>
    norm_num [pick,unitZ,Pi.single_apply,h,hn,Ne.symm hn] at hh

theorem enlarged_inj (he : enlarged c i = enlarged d j) : c = d ∧ i = j := by
  rw [enlarged_eq,enlarged_eq,add_assoc,add_assoc] at he
  have hh := half_rep_eq (add_left_cancel he)
  subst d
  have hz := iv_injective (add_left_cancel (add_left_cancel he))
  exact ⟨rfl,pick_inj c (sub_left_inj.mp hz)⟩

def outers (C : BCode) := (Finset.univ : Finset C).biUnion
  fun c => Finset.univ.image (enlarged c.val)

theorem outers_card (h : Golay C) : (outers C).card = 98304 := by
  rw [outers,inj_card (Finset.univ : Finset C) (fun _ => Finset.univ)
    (fun c => enlarged c.val) 24,Finset.card_univ,← Nat.card_eq_fintype_card,h.size]
  · simp [Ax]
  intro a _ i _ b _ j _ he
  exact ⟨Subtype.ext (enlarged_inj he).1,(enlarged_inj he).2⟩

theorem outers_mem (h : Golay C) (hx : x ∈ outers C) : Outer C x ∧ q x = 2 := by
  obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  refine ⟨⟨u.val,u.property,_,?_,enlarged_eq _ _⟩,enlarged_norm _ _⟩
  have hd := h.doubly _ u.property
  unfold wt at hd
  rw [Int.odd_iff,map_sub,pick,map_zsmul,smul_eq_mul,tot_unitZ]
  omega

end Shell

end
end Leech24.Frame
