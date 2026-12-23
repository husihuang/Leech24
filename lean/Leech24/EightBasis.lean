import Leech24.EightDirections
import Leech24.Parity

/-!
# A full orthonormal basis for every parity class meeting the eighth shell
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

open Real (sqrt)
variable {z u p : Space} {t : Ax → ℝ} {σ : ℝ}

theorem eight_min (hw : w ∈ Standard.Λ) (hq : q w = 8) (u : Space)
    (hu : u ∈ paritySet Standard.Λ w) : 8 ≤ q u := by
  by_contra! ha
  rcases short_unique standard_min hw hu.2.symm ha hq.le with he|he
  · rw [he,hq] at ha; exact lt_irrefl _ ha
  rw [he,q_neg,hq] at ha; exact lt_irrefl _ ha

structure EightBasis (w : Space) (b : OrthonormalBasis Ax ℝ Space) : Prop where
  mem : w ∈ Standard.Λ
  norm : q w = 8
  source : ∀ i, sqrt 8 • b i ∈ paritySet Standard.Λ w
  axes : ∀ u ∈ shell8 Standard.Λ w, ∃ i, u = sqrt 8 • b i ∨ u = -(sqrt 8 • b i)

theorem eight_basis (hw : w ∈ Standard.Λ) (hq : q w = 8) :
    ∃ b, EightBasis w b := by
  have hl := eight_min hw hq
  let S := lines (shell8 Standard.Λ w)
  have hc : Nat.card (↥S) = 24 := by
    simpa [Ax,Space] using (long_counts standard_min standard_covers hw hl).1
  letI : Finite (↥S) := (lines_finite (class_finite (L := Standard.Λ) w 8)).to_subtype
  letI := Fintype.ofFinite (↥S)
  let e : Ax ≃ ↥S := (Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card (α := ↥S)).symm.trans hc)).symm
  let a : Ax → Space := fun i => signRep (e i)
  let f : Ax → Space := fun i => (sqrt 8)⁻¹ • a i
  have hs (i) : a i ∈ shell8 Standard.Λ w := signRep_mem _
  have hn (i) : q (a i) = 8 := le_antisymm (hs i).2 (hl _ (hs i).1)
  have ho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    split
    · subst j
      rw [real_inner_self_eq_norm_sq,← q]
      unfold f
      rw [q_smul,inv_pow,Real.sq_sqrt (by norm_num),hn]; norm_num
    · rename_i hij
      obtain ⟨hd,hm⟩ := signRep_distinct (e.injective.ne hij)
      have hp := long_perpendicular standard_min hl _ (hs i) _ (hs j) hd hm
      simp [f,real_inner_smul_left,real_inner_smul_right,hp]
  have ht := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space,Ax])
  let b := OrthonormalBasis.mk ho ht.ge
  have hb (i : Ax) : sqrt 8 • b i = a i := by
    rw [show ⇑b = f from OrthonormalBasis.coe_mk ho ht.ge]
    exact smul_inv_smul₀ (by positivity) _
  refine ⟨b,hw,hq,fun i => by rw [hb]; exact (hs i).1,?_⟩
  intro u hu
  obtain ⟨j,hj⟩ := signRep_cover hu
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ⟨i,by rw [hb]; exact hj⟩

theorem EightBasis.hit (h : EightBasis w b) : ∃ i, w = sqrt 8 • b i ∨ w = -(sqrt 8 • b i) :=
  h.axes _ ⟨⟨h.mem,SameClass.refl _⟩,h.norm.le⟩

end
end Leech24.Rigidity
