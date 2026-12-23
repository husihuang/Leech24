import Leech24.LineFix
import Leech24.SimplexAxis
import Leech24.EightOrbit

/-!
# Averaging over all automorphisms sending the marked direction to the first axis
-/
namespace Leech24.Simplex
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Cycles Symmetry Finset
open Real (sqrt)
variable {x v e w : Space} {i j : Ax} {g : Aut}
  {b : OrthonormalBasis Ax ℝ Space} {d : Ax → ℝ}
  {P : Space ≃L[ℝ] Space} {t B : ℝ}

def target := (sqrt 8) • basisVec 0

def aligned := univ.filter fun g : Aut => g.val marked = target

theorem aligned_iff : g ∈ aligned ↔ g.val marked = target := by simp [aligned]

theorem alignable : aligned.Nonempty := by
  obtain ⟨g,hg⟩ := eight_axis marked_mem marked_q
  refine ⟨g,aligned_iff.mpr ?_⟩
  rw [hg,target,show sqrt 8 = sqrt 2 * 2 by
    rw [show (8:ℝ) = 2*2^2 by norm_num,Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]]

theorem FixFirst.permutes {a : Aut} (ha : FixFirst a) (g : Aut) :
    a*g ∈ aligned ↔ g ∈ aligned := by
  rw [aligned_iff,aligned_iff]
  change a.val (g.val marked) = target ↔ _
  have he : a.val target = target := by rw [target,map_smul,ha]
  rw [← he,show a.val (g.val marked) = a.val target ↔ g.val marked = target from
    a.val.injective.eq_iff,he]

def sample (f : Space → ℝ) (g : Aut) := mean fun i => f (g.val (Y i))

def E (f : Space → ℝ) := ∑ g ∈ aligned, sample f g

def mass := (aligned.card:ℝ)

theorem mass_pos : 0 < mass := by unfold mass; exact_mod_cast Finset.card_pos.mpr alignable

theorem E_const (c : ℝ) : E (fun _ => c) = mass*c := by
  simp [E,sample,mean,sum_const,nsmul_eq_mul,mass]

theorem E_sum (f : Space → Ax → ℝ) :
    E (fun x => ∑ i, f x i) = ∑ i, E (fun x => f x i) := by
  simp only [E,sample,mean]
  rw [sum_comm (s := (univ : Finset Ax)) (t := aligned)]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_div,sum_comm]

theorem E_mul (c : ℝ) (f : Space → ℝ) :
    E (fun x => c*f x) = c*E f := by
  simp only [E,sample,mean,← mul_sum,mul_div_assoc]

theorem E_inv {a : Aut} (ha : FixFirst a) (f : Space → ℝ) :
    E (fun x => f (a.val x)) = E f := by
  have hs := Equiv.sum_comp (Equiv.mulLeft a)
    (fun g => if g ∈ aligned then sample f g else 0)
  change (∑ g, if a*g ∈ aligned then sample f (a*g) else 0) = _ at hs
  simp only [ha.permutes,← sum_filter,filter_mem_eq_inter,univ_inter] at hs
  exact hs

theorem success (f : Space → ℝ) (c : ℝ) (he : mass*c ≤ E f) :
    ∃ g, c ≤ sample f g := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty alignable (fun g _ => h g)
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.not_ge he

end
end Leech24.Simplex
