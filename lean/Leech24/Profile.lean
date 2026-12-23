import Leech24.RankCaps

/-!
# The prefix envelope of the spectrum in C.8.1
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

def profile (K : ℝ) (j : ℕ) :=
  if j = 0 then (0:ℝ) else if j = 1 then K else cutoff j

def edge (K : ℝ) (j : ℕ) := profile K (j+1) - profile K j

def coord (j : ℕ) : Ax := ⟨j%24,Nat.mod_lt j (by decide)⟩

theorem to_range (f : Ax → ℝ) : ∑ i, f i = ∑ j ∈ range 24, f (coord j) := by
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun j => f (coord j)) 24)
  exact sum_congr rfl fun i _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)

theorem coord_lt (h : n < 24) : (coord n).val = n := Nat.mod_eq_of_lt h

theorem edge_sum (K : ℝ) (n : ℕ) : ∑ j ∈ range n, edge K j = profile K n := by
  unfold edge; rw [sum_range_sub]; simp [profile]

theorem total_edge (K : ℝ) : ∑ j ∈ range 24, edge K j = 0 := by
  rw [edge_sum]; norm_num [profile,cutoff,min_def]

theorem caps.prefix (hp : caps d) (hu : ∀ i, d i ≤ K)
    (e : Equiv.Perm Ax) (hn : 1 ≤ n) (hm : n ≤ 23) :
    ∑ j ∈ range n, d (e (coord j)) ≤ profile K n := by
  by_cases h : n = 1
  · subst n
    simpa [profile] using hu (e (coord 0))
  have hi : Set.InjOn (fun j => e (coord j)) ↑(range n) := by
    intro u hu v hv he
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    have hh := congrArg Fin.val (e.injective he)
    rwa [coord_lt (by omega : u < 24),coord_lt (by omega : v < 24)] at hh
  have hc := (card_image_of_injOn hi).trans (card_range n)
  have hx := hp _ (card_pos.mp (hc.symm ▸ hn : 0 < _)) (hc.trans_le hm)
  rw [sum_image hi,hc] at hx
  simpa [profile,h,show n ≠ 0 by omega] using hx.le

end
end Leech24.Rigidity
