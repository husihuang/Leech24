import Leech24.PairRemoval

/-!
# Orthogonal invariance through degree eight with one symmetric pair (Appendix D.5)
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

omit [Fintype I] in
theorem Isotropic.add (hr : Isotropic R) (hs : Isotropic S) : Isotropic (R+S) :=
  fun g x => congrArg₂ (· + ·) (hr g x) (hs g x)

theorem Stable.interpolate (hr : Stable R) (hn : Fintype.card I ≤ 8)
    (s : Finset (I → Ax)) :
    ∃ S : Mult I, Isotropic S ∧ (∀ d ∈ s, Paired d → entry (R-S) d = 0) ∧
      ∀ d, Function.Injective d → Fintype.card I = 8 → entry (R-S) d = entry R d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => rfl,by simp,by simp⟩
  | @insert c t _ ih =>
    obtain ⟨S,hs,hv,he⟩ := ih
    by_cases hc : Paired c
    · obtain ⟨A,ha,hc',hf,hg⟩ := (hr.sub hs.stable).remove_one hn hc
      refine ⟨S+A,hs.add ha,?_,?_⟩
      · intro d hd hp
        rw [← sub_sub]
        rcases mem_insert.mp hd with rfl|ht
        · exact hc'
        exact hf _ hp (hv _ ht hp)
      intro d hd hh
      rw [← sub_sub,hg d hd hh,he d hd hh]
    refine ⟨S,hs,fun d hd hp => ?_,he⟩
    rcases mem_insert.mp hd with rfl|ht
    · contradiction
    exact hv _ ht hp

theorem Stable.reduce (hr : Stable R) (hn : Fintype.card I ≤ 8) :
    ∃ S : Mult I, Isotropic S ∧ Reduced (R-S) ∧
      ∀ d, Function.Injective d → Fintype.card I = 8 → entry (R-S) d = entry R d := by
  obtain ⟨S,hs,hv,he⟩ := hr.interpolate hn univ
  exact ⟨S,hs,⟨hr.sub hs.stable,fun c => hv c (mem_univ _)⟩,he⟩

theorem Stable.low (hr : Stable R) (hn : Fintype.card I < 8) : Isotropic R := by
  obtain ⟨S,hs,hv,_⟩ := hr.reduce hn.le
  rwa [sub_eq_zero.mp (hv.short hn)]

/-- Tensor proposition D.5. The tensor may have any index set of at most
eight elements. Symmetry in one specified pair suffices. -/
theorem tensor_invariance [DecidableEq I] (hr : Stable R) (hn : Fintype.card I ≤ 8)
    (hab : a ≠ b) (hs : ∀ x, R (x ∘ Equiv.swap a b) = R x) : Isotropic R := by
  obtain ⟨S,hi,hv,he⟩ := hr.reduce hn
  have hz : R-S = 0 := by
    apply hv.rigid hn hab
    intro c hc
    rw [he c hc.1 hc.order,he _ (hc.1.comp (Equiv.swap a b).injective) hc.order]
    exact hs (fun t => basisVec (c t))
  rwa [sub_eq_zero.mp hz]

end
end Leech24.Symmetry
