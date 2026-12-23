import Leech24.InvariantTensor

/-!
# Multilinear products of bilinear forms on ordered pairs of slots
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

open Function
variable [DecidableEq I] {s : Finset I}

abbrev Bil := Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ

def rawProduct (L : I → Bil) (x : I × Bool → Space) :=
  ∏ k, L k (x (k,false)) (x (k,true))

theorem raw_at (L : I → Bil) (x : I × Bool → Space) (j : I) (b : Bool) (v : Space) :
    rawProduct L (update x (j,b) v) =
    (if b then L j (x (j,false)) v else L j v (x (j,true))) *
      ∏ k ∈ univ.erase j, L k (x (k,false)) (x (k,true)) := by
  rw [rawProduct,← mul_prod_erase _ _ (mem_univ j)]
  congr 1
  · cases b <;> simp
  apply prod_congr rfl
  intro k hk
  simp [(mem_erase.mp hk).1]

def biProduct (L : I → Bil) : Mult (I × Bool) :=
  MultilinearMap.mk' (rawProduct L)
    (by
      rintro x ⟨j,b⟩ u v
      simp only [raw_at]
      cases b <;> simp [add_mul])
    (by
      rintro x ⟨j,b⟩ c v
      simp only [raw_at]
      cases b <;> simp [mul_assoc])

theorem biProduct_eq (L : I → Bil) (x : I × Bool → Space) :
    biProduct L x = ∏ k, L k (x (k,false)) (x (k,true)) := rfl

variable {J : Type} [Fintype J] [DecidableEq J]

def delta (e : J × Bool ≃ I) : Mult I :=
  MultilinearMap.domDomCongr e (biProduct (fun _ => innerₗ Space))

omit [Fintype I] [DecidableEq I] in
theorem delta_apply (e : J × Bool ≃ I) (x : I → Space) :
    delta e x = ∏ k, ⟪x (e (k,false)),x (e (k,true))⟫ := rfl

omit [Fintype I] [DecidableEq I] in
theorem delta_invariant (e : J × Bool ≃ I) : Isotropic (delta e) := by
  intro g x
  simp only [delta_apply,g.inner_map_map]

end
end Leech24.Symmetry
