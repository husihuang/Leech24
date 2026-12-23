import Leech24.HoleData7
import Leech24.HoleData9
import Leech24.HoleData25

/-!
# The complete sets of nearest neighbours in Table D1
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {a b : Fin r} {y : Fin r → Fin n → Space}

theorem off_diagonal {a b : Fin r} {i j : Fin n} (h : (a,i) ≠ (b,j)) :
    gram a i b j ≤ 0 := by
  unfold gram
  split
  · subst b
    have he : j ≠ i := by rintro rfl; contradiction
    rw [edge,if_neg he]
    split_ifs <;> norm_num
  exact le_rfl

namespace Witness
variable (W : Witness r n)

def siteList : Finset Space :=
  univ.image (fun x : Fin r × Fin n => siteNum (W.sites x.1 x.2))

theorem site_inj :
    Function.Injective (fun x : Fin r × Fin n => siteNum (W.sites x.1 x.2)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  by_contra hh
  have he' : W.rel a i = W.rel b j :=
    congrArg (fun z => z - ctr n W.centerNum) he
  have hv := W.metric a i b j
  rw [he',real_inner_self_eq_norm_sq,← q,W.length] at hv
  have ht : (gram a i b j : ℝ) ≤ 0 := by exact_mod_cast off_diagonal hh
  linarith

theorem count : W.siteList.card = r*n := by
  rw [siteList,card_image_of_injective _ W.site_inj,card_univ]
  simp

theorem list_eq [NeZero r] :
    (W.siteList : Set Space) = {x ∈ Standard.Λ | q (x - W.hole.center) ≤ 2} := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp hx
    have hs := site_mem _ (W.valid a i)
    exact ⟨hs,(W.nearest _ hs).mpr ⟨a,i,rfl⟩⟩
  · rintro ⟨hl,hq⟩
    obtain ⟨a,i,hi⟩ := (W.nearest x hl).mp hq
    exact mem_image.mpr ⟨(a,i),mem_univ _,hi.symm⟩

theorem deep [NeZero r] (x : Space) (hx : x ∈ Standard.Λ) : 2 ≤ q (x - W.hole.center) := by
  by_contra! hl
  obtain ⟨a,i,rfl⟩ := (W.nearest x hx).mp hl.le
  exact (W.length a i).ge.not_gt hl

end Witness

theorem table_D1 : hole7.siteList.card = 28 ∧ hole9.siteList.card = 27 ∧
    hole25.siteList.card = 25 := by
  rw [Witness.count,Witness.count,Witness.count]
  decide

end
end Leech24.Cycles
