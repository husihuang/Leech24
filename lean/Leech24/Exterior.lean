import Leech24.BlockWeights

/-!
# The shortest exterior representative of an order-four lift
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def basePoint (w a : Word) := (1/2:ℝ) • half w - half a
def exterior (w a : Word) := supp a ∩ (supp w)ᶜ
def rest (w : Word) (f : Finset Ax) := (supp w ∪ f)ᶜ

structure Shortest (N : Submodule ℤ Space) (w : Word) (f : Finset Ax) : Prop where
  disj : Disjoint (supp w) f
  min : ∀ c ∈ code N, width c f ≤ width c (rest w f)

variable {N : Submodule ℤ Space} {w a c : Word} {f : Finset Ax}

theorem base_add (ha : ModIn N (basePoint w a)) (hc : c ∈ code N) :
    ModIn N (basePoint w (a+c)) := by
  have he : basePoint w (a+c) = basePoint w a - half c + iv (carry a c) := by
    rw [basePoint,basePoint,show half (a+c) = half a+half c-iv (carry a c) by
      rw [half_add,add_sub_cancel_right]]
    abel
  rw [he]
  exact (ha.sub (ModIn.half hc)).shift _

theorem base_exists {x : Space} {z : ZVec} (hx : x ∈ N) (he : x+x = half w + iv z) :
    ∃ a, ModIn N (basePoint w a) := by
  have hh : (1/2:ℝ) • half w-x+((1/2:ℝ) • half w-x) = iv (-z) := by
    rw [show ∀ a b : Space, (a-b)+(a-b) = a+a-(b+b) by intros; abel,he,
      ← two_smul ℝ,smul_smul,map_neg]
    norm_num
  obtain ⟨v,hv⟩ := half_from_double hh
  refine ⟨red (-z),-v,?_⟩
  rw [basePoint,map_neg iv v,← eq_sub_iff_add_eq.mp hv.symm]
  convert hx using 1
  abel

theorem exterior_disj (w a : Word) : Disjoint (supp w) (exterior w a) := by
  rw [Finset.disjoint_left]
  exact fun _ hi h => (Finset.mem_compl.mp (Finset.mem_inter.mp h).2) hi

theorem rest_disj (w : Word) (f : Finset Ax) : Disjoint f (rest w f) := by
  exact Disjoint.mono_left (Finset.subset_union_right) disjoint_compl_right

theorem rest_part (hd : Disjoint (supp w) f) : f ∪ rest w f = (supp w)ᶜ := by
  ext i
  have h : i ∈ supp w → i ∉ f := fun hi => Finset.disjoint_left.mp hd hi
  simp only [rest,Finset.mem_union,Finset.mem_compl]
  tauto

theorem exterior_change (w a c : Word) :
    (exterior w (a+c)).card + width c (exterior w a) =
    (exterior w a).card + width c (rest w (exterior w a)) := by
  let s := (supp w)ᶜ
  have hh := support_identity (trim s a) (trim s c)
  rw [← trim_add,trim_supp,trim_supp,trim_supp] at hh
  have he : (supp a ∩ s) ∩ (supp c ∩ s) = supp c ∩ exterior w a := by
    ext i; simp [exterior,s]; tauto
  rw [he] at hh
  have ht := width_union (rest_disj w (exterior w a)) c
  rw [rest_part (exterior_disj w a)] at ht
  change width c s = _ at ht
  change (exterior w (a+c)).card + 2*width c (exterior w a) =
    (exterior w a).card + width c s at hh
  omega

theorem shortest_exists (h : ∃ a, ModIn N (basePoint w a)) :
    ∃ a, ModIn N (basePoint w a) ∧ Shortest N w (exterior w a) := by
  let t := Finset.univ.filter (fun a => ModIn N (basePoint w a))
  have ht : t.Nonempty := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image t (fun b => (exterior w b).card) ht
  have he := (Finset.mem_filter.mp ha).2
  refine ⟨a,he,exterior_disj _ _,fun c hc => ?_⟩
  have hv := hm (a+c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,base_add he hc⟩)
  have hh := exterior_change w a c
  omega

end
end Leech24.Frame
