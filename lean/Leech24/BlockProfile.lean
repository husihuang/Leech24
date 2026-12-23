import Leech24.ResidueSigns
import Leech24.FlipDigits

/-!
# Evaluation of the two-choice enumerator by block weights
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

def overSet (p : ℤ) (b : ZVec) (s : Finset Ax) : Profile :=
  ⟨∑ i ∈ s, b i ^2, ∑ i ∈ s, b i,
    ∏ i ∈ s, (1+radix^increase p (b i)),
    ∏ i ∈ s, (1+(-1)*radix^increase p (b i))⟩

theorem merge_union {s t : Finset Ax} (h : Disjoint s t) (p : ℤ) (b : ZVec) :
    merge (overSet p b s) (overSet p b t) = overSet p b (s ∪ t) := by
  simp only [merge,overSet,Finset.sum_union h,Finset.prod_union h]

theorem blockProfile_eq {s : Finset Ax} {j : ℤ} {l : ZVec}
    (hl : ∀ i ∈ s, l i = j) (p k : ℤ) (c : Word) :
    blockProfile p k j s.card (width c s) = overSet p (baseVec p k l c) s := by
  let f := fun a : ℤ => center p (2*k*j+p*a)
  have he (a : ℤ) (i : Ax) (hi : i ∈ s) (hx : bits c i = a) :
      baseVec p k l c i = f a := by rw [baseVec,residue,hl i hi,hx]
  have hs (g : ℤ → ℤ) :
      ∑ i ∈ s, g (baseVec p k l c i) =
        ((s.card-width c s:ℕ):ℤ)*g (f 0) + (width c s:ℤ)*g (f 1) := by
    simpa only [nsmul_eq_mul] using
      block_sum s c (fun i => g (baseVec p k l c i)) (g (f 0)) (g (f 1))
        (fun i hi x => congrArg g (he _ i hi x)) (fun i hi x => congrArg g (he _ i hi x))
  have ht (g : ℤ → ℤ) :
      ∏ i ∈ s, g (baseVec p k l c i) = g (f 0)^(s.card-width c s) * g (f 1)^width c s :=
    block_prod s c (fun i => g (baseVec p k l c i)) (g (f 0)) (g (f 1))
      (fun i hi x => congrArg g (he _ i hi x)) (fun i hi x => congrArg g (he _ i hi x))
  unfold blockProfile merge singleProfile overSet
  congr 1
  · exact (hs (fun x => x^2)).symm
  · exact (hs id).symm
  · exact (ht (fun x => 1+radix^increase p x)).symm
  · exact (ht (fun x => 1+(-1)*radix^increase p x)).symm

end
end Leech24.Frame
