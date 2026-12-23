import Leech24.PairVanishing

/-!
# Filling two reserved slots of a component
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

variable {R S : Mult I} {g : Rot}

open Function
variable [DecidableEq I] {s : Finset I}

variable {X Y : Type}

def fill (s : Finset I) (v : ↥(sᶜ) → X) (t : X) (a : I) : X :=
  if h : a ∈ sᶜ then v ⟨a,h⟩ else t

theorem fill_in (ha : a ∈ s) (v : ↥(sᶜ) → X) (t : X) : fill s v t a = t := by
  simp [fill,ha]

theorem fill_out (ha : a ∈ sᶜ) (v : ↥(sᶜ) → X) (t : X) :
    fill s v t a = v ⟨a,ha⟩ := dif_pos ha

theorem fill_map (f : X → Y) (v : ↥(sᶜ) → X) (t : X) :
    fill s (fun j => f (v j)) (f t) = fun a => f (fill s v t a) := by
  ext a
  unfold fill
  split <;> rfl

theorem fill_update (v : ↥(sᶜ) → X) (t : X) (j : ↥(sᶜ)) (u : X) :
    fill s (update v j u) t = update (fill s v t) j.val u := by
  funext a
  by_cases ha : a = j.val
  · subst a
    rw [fill_out j.property,update_self,update_self]
  rw [update_of_ne ha]
  by_cases he : a ∈ sᶜ
  · rw [fill_out he,fill_out he,update_of_ne (show (⟨a,he⟩ : ↥(sᶜ)) ≠ j from
      fun h => ha (congrArg Subtype.val h))]
  simp only [fill,dif_neg he]

theorem fill_freq (s : Finset I) (c : ↥(sᶜ) → Ax) (i j : Ax) :
    freq (fill s c i) j = freq c j + if i=j then s.card else 0 := by
  simp only [freq,positions,card_filter]
  rw [← sum_compl_add_sum s]
  congr 1
  · rw [sum_subtype (p := fun x => x ∈ sᶜ) sᶜ (fun _ => Iff.rfl)]
    exact sum_congr rfl (fun i _ => by rw [fill_out i.property])
  rw [sum_congr rfl (g := fun _ => if i=j then 1 else 0)
    (fun a ha => by rw [fill_in ha])]
  split <;> simp_all

theorem fill_recovers (s : Finset I) (c : I → X) (v : X) (he : ∀ i ∈ s, c i = v) :
    fill s (fun i => c i.val) v = c := by
  funext i
  by_cases h : i ∈ s
  · rw [fill_in h,he _ h]
  exact fill_out (mem_compl.mpr h) _ _

end
end Leech24.Symmetry
