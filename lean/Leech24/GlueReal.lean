import Leech24.GlueStructure
import Leech24.GlueGlobal
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Tactic.FunProp

/-!
# The two real forms and their exact scaling to integral tests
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

abbrev Ambient := (Fin 4 → ℝ) × (Fin 3 → ℝ) × (Fin 17 → ℝ)

def embed : Record →+ Ambient where
  toFun r := (fun j => (r.1 j:ℝ)/2,fun j => (r.2.1 j:ℝ),fun j => 3*(r.2.2 j:ℝ))
  map_zero' := by ext j <;> simp
  map_add' := by
    intro a b
    ext j <;> simp <;> ring

theorem embed_inj : Function.Injective embed := by
  intro a b he
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext j
    have hh : (a.1 j:ℝ)/2 = (b.1 j:ℝ)/2 := congrArg (fun t : Ambient => t.1 j) he
    exact_mod_cast (show (a.1 j:ℝ) = b.1 j by linarith)
  · funext j
    exact_mod_cast (show (a.2.1 j:ℝ) = b.2.1 j from congrArg (fun t : Ambient => t.2.1 j) he)
  funext j
  have hh : 3*(a.2.2 j:ℝ) = 3*(b.2.2 j:ℝ) := congrArg (fun t : Ambient => t.2.2 j) he
  exact_mod_cast (show (a.2.2 j:ℝ) = b.2.2 j by linarith)

def ss {n : ℕ} (p : Fin n → ℝ) := ∑ j, p j ^ 2

def eucl (x : Ambient) := ss x.1 + ss x.2.1 + ss x.2.2

def form (e : Bool) (x : Ambient) : ℝ :=
  if e then 102/100*ss x.1 - 1/100*(∑ j, x.1 j)^2 +
    99/100*ss x.2.1 + 1/100*(x.2.1 2)^2 + ss x.2.2
  else 102/100*ss x.1 + 98/100*ss x.2.1 + ss x.2.2

theorem ss_nn {n : ℕ} (p : Fin n → ℝ) : 0 ≤ ss p := sum_nonneg fun _ _ => sq_nonneg _

theorem ss_embed1 (r : Record) : ss (embed r).1 = (normZ r.1:ℝ)/4 := by
  simp only [embed,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ss,div_pow,normZ,
    Int.cast_sum,Int.cast_pow,← sum_div]
  norm_num

theorem ss_embed2 (r : Record) : ss (embed r).2.1 = (normZ r.2.1:ℝ) := by
  simp [embed,ss,normZ]

theorem ss_embed3 (r : Record) : ss (embed r).2.2 = 9*(normZ r.2.2:ℝ) := by
  simp only [embed,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ss,mul_pow,normZ,
    Int.cast_sum,Int.cast_pow,← mul_sum]
  norm_num

theorem original (r : Record) : 4*eucl (embed r) = (baseQ r:ℝ) := by
  rw [eucl,ss_embed1,ss_embed2,ss_embed3,baseQ]
  push_cast
  ring

theorem deformed_val (e : Bool) (r : Record) : 400*form e (embed r) = (newQ e r:ℝ) := by
  have ht : ∑ j, (embed r).1 j = (totalY r.1:ℝ)/2 := by simp [embed,totalY,sum_div]
  have h2 : (embed r).2.1 2 = (r.2.1 2:ℝ) := rfl
  cases e <;> simp only [form,Bool.false_eq_true,if_false,if_true,ss_embed1,ss_embed2,
    ss_embed3,ht,h2,newQ,deformed] <;> push_cast <;> ring

theorem ss_scale {n : ℕ} (p : Fin n → ℝ) (u : ℝ) : ss (u • p) = u^2*ss p := by
  simp [ss,mul_pow,mul_sum]

theorem form_scale (e : Bool) (x : Ambient) (u : ℝ) : form e (u • x) = u^2*form e x := by
  cases e <;> simp [form,ss_scale,← mul_sum] <;> ring

theorem form_cmp (e : Bool) (x : Ambient) : 98/100 * eucl x ≤ form e x := by
  have he : (∑ j, x.1 j)^2 ≤ 4*ss x.1 := by
    simp only [ss,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (x.1 0 + (x.1 1 + (x.1 2 + x.1 3)))^2 ≤
      4*((x.1 0)^2+((x.1 1)^2+((x.1 2)^2+(x.1 3)^2)))
    linarith only [sq_nonneg (x.1 0-x.1 1),sq_nonneg (x.1 0-x.1 2),sq_nonneg (x.1 0-x.1 3),
      sq_nonneg (x.1 1-x.1 2),sq_nonneg (x.1 1-x.1 3),sq_nonneg (x.1 2-x.1 3)]
  cases e <;> norm_num [form,eucl] <;>
    linarith only [ss_nn x.1,ss_nn x.2.1,ss_nn x.2.2,he,sq_nonneg (x.2.1 2)]

end
end Leech24.SwitchTest
