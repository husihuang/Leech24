import Leech24.SupportingBall
import Mathlib.Algebra.Order.Group.PiLex

/-!
# Finite lexicographic maximization in a compact polytope
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Set Metric Filter
open scoped Topology
variable {L : Submodule ℤ Space} {x c z v : Space} {t : ℝ}

def key (z : Space) : Lex (Ax → ℝ) := toLex z.ofLp

theorem key_injective : Function.Injective key := by
  intro a b h
  ext i
  exact congrFun (congrArg ofLex h) i

theorem key_add (a b : Space) : key (a+b) = key a + key b := rfl

theorem key_add_iff (a b d : Space) : key (d+a) < key (d+b) ↔ key a < key b := by
  rw [key_add,key_add,add_lt_add_iff_left]

variable {ι : Type*} {f : ι → Space}

def First (f : ι → Space) (s : Finset ι) (K : Set (ι → ℝ)) (p : ι → ℝ) :=
  ∀ b ∈ K, ∀ i ∈ s, (∀ j ∈ s, key (f j) < key (f i) → b j = p j) → b i ≤ p i

theorem first_exists (hf : Function.Injective f) (s : Finset ι)
    {K : Set (ι → ℝ)} (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ p ∈ K, First f s K p := by
  induction s using Finset.strongInductionOn generalizing K with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · obtain ⟨p,hp⟩ := hn
      exact ⟨p,hp,fun _ _ i hi => False.elim (by simp [he] at hi)⟩
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image (fun j => key (f j)) hs
    obtain ⟨a,ha,hm⟩ := hc.exists_isMaxOn hn (continuous_apply i).continuousOn
    let T := K ∩ {y | y i = a i}
    have ht : IsCompact T := hc.inter_right (isClosed_eq (continuous_apply _) continuous_const)
    obtain ⟨p,⟨hp,he⟩,hx⟩ := ih (s.erase i) (Finset.erase_ssubset hi) ht ⟨a,ha,rfl⟩
    change p i = a i at he
    refine ⟨p,hp,fun b hb j hj h => ?_⟩
    by_cases hij : j = i
    · subst j; rw [he]; exact hm hb
    have hlt := lt_of_le_of_ne (hmin j hj) ((key_injective.comp hf).ne (Ne.symm hij))
    exact hx b ⟨hb,(h i hi hlt).trans he⟩ j (Finset.mem_erase.mpr ⟨hij,hj⟩)
      (fun k hk => h k (Finset.mem_of_mem_erase hk))

end
end Leech24.Tiling
