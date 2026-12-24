import Leech24.GlueLattice
import Mathlib.Algebra.BigOperators.Pi

/-!
# Spanning the full ambient space using the three coordinate blocks
-/
namespace Leech24.SwitchTest
noncomputable section
open Module
open scoped Classical

open Finset
variable {e : Bool} {u : InnerKey} {v : OuterKey}
open Matrix
open scoped Matrix
variable {y : Y} {z : Z} {w : Tail} {r : Record} {k : Addr}
variable {x : Ambient}

theorem span_decomposition (x : Ambient) :
    x = (∑ j : Fin 4, (2*x.1 j) • embed (Pi.single j 1,0,0)) +
      (∑ j : Fin 3, x.2.1 j • embed (0,Pi.single j 1,0)) +
      (∑ j : Fin 17, (x.2.2 j/3) • embed (0,0,Pi.single j 1)) := by
  ext i <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,embed,Pi.single_apply,
    apply_ite,ite_div]
  ring

instance full (e : Bool) : IsZLattice ℝ (M e) where
  span_top := by
    apply top_unique
    intro x _
    rw [span_decomposition x]
    let G := Submodule.span ℝ (M e : Set Ambient)
    exact G.add_mem (G.add_mem
      (G.sum_mem fun _ _ => G.smul_mem _ (embed_span e _))
      (G.sum_mem fun _ _ => G.smul_mem _ (embed_span e _)))
      (G.sum_mem fun _ _ => G.smul_mem _ (embed_span e _))

theorem rank (e : Bool) : finrank ℤ (M e) = 24 :=
  (ZLattice.rank ℝ (M e)).trans dim24

theorem parallelogram_ss {n : ℕ} (p t : Fin n → ℝ) :
    ss (p+t) + ss (p-t) = 2*ss p + 2*ss t := by
  simp only [ss,Pi.add_apply,Pi.sub_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem parallelogram (e : Bool) (x y : Ambient) :
    form e (x+y) + form e (x-y) = 2*form e x + 2*form e y := by
  cases e <;> simp [form,sum_add_distrib,sum_sub_distrib] <;>
    linarith only [parallelogram_ss x.1 y.1,parallelogram_ss x.2.1 y.2.1,
      parallelogram_ss x.2.2 y.2.2]

end
end Leech24.SwitchTest
