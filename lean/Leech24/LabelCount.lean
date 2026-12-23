import Leech24.AutGroup

/-!
# Labels, multiplicities and pair patterns in tensor components
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

variable {I : Type} [Fintype I]
  {c d : I → Ax} {i j : Ax} {a b : I}

def labels (c : I → Ax) := univ.image c
def positions (c : I → Ax) (i : Ax) := univ.filter (fun a => c a = i)
def freq (c : I → Ax) (i : Ax) := (positions c i).card
def Paired (c : I → Ax) := ∀ i ∈ labels c, freq c i = 2
def Doubled (c : I → Ax) := ∀ i ∈ labels c, Even (freq c i)
def Same (c d : I → Ax) := ∀ a b, c a = c b ↔ d a = d b

theorem mem_labels : i ∈ labels c ↔ ∃ a, c a = i := by simp [labels]

theorem in_labels (c : I → Ax) (a : I) : c a ∈ labels c := mem_labels.mpr ⟨a,rfl⟩

@[simp] theorem mem_positions : a ∈ positions c i ↔ c a = i := by simp [positions]

theorem freq_pos : 0 < freq c i ↔ i ∈ labels c := by
  rw [freq,Finset.card_pos,mem_labels]; simp [Finset.Nonempty]

theorem label_bound (c : I → Ax) : (labels c).card ≤ Fintype.card I :=
  card_image_le.trans_eq card_univ

theorem labels_injective : Function.Injective c ↔ (labels c).card = Fintype.card I := by
  rw [← card_univ,labels,card_image_iff]
  exact ⟨fun h => h.injOn,fun h a b => h (mem_univ a) (mem_univ b)⟩

theorem sum_freq (c : I → Ax) : ∑ i ∈ labels c, freq c i = Fintype.card I := by
  rw [show freq c = (fun i => (univ.filter fun a => c a = i).card) from rfl,
    sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun a _ => in_labels c a),card_univ]

theorem Doubled.min (h : Doubled c) (hi : i ∈ labels c) : 2 ≤ freq c i := by
  have hp := freq_pos.mpr hi
  obtain ⟨n,hn⟩ := h i hi
  omega

theorem Doubled.bound (h : Doubled c) : (labels c).card * 2 ≤ Fintype.card I := by
  simpa only [sum_const,smul_eq_mul,sum_freq] using
    sum_le_sum (s := labels c) (fun _ hi => h.min hi)

theorem Doubled.paired (h : Doubled c) (he : Fintype.card I ≤ (labels c).card * 2) :
    Paired c := by
  have eq := sum_eq_sum_iff_of_le (s := labels c) (fun _ hi => h.min hi)
  have hh := eq.mp (by rw [sum_freq,sum_const,smul_eq_mul]; exact le_antisymm h.bound he)
  exact fun i hi => (hh i hi).symm

theorem Paired.bound (h : Paired c) : (labels c).card * 2 = Fintype.card I := by
  rw [← sum_freq c,sum_congr rfl h,sum_const,smul_eq_mul]

end
end Leech24.Symmetry
