import Leech24.ExteriorInequality

/-!
# The Frobenius estimate for the gap to any exterior lattice point
-/
namespace Leech24.ExteriorBounds
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Frame Frame.Standard Cycles Finset
open Real (sqrt)
variable {n r : ℕ} [NeZero n] [NeZero r]
  {i j l : Fin n} {a b : Fin r} {x y z : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)} {θ : Fin r → ℝ}
  {p c : Fin r → Fin n → ℝ} {k : ℕ}


variable {m : Fin r → Fin n → ℕ}

variable {V W : Tensor} {s t u : ℝ}

variable {d e : Space}

/-- In particular this applies at n = 25 with the unique probability
vector. The moment matrix in the inner product has its trace removed. -/
theorem Family.equation_F10 (h : Family r n) (hg : IsGram H.y) (ht : Probability θ)
    (hd : Equalizes H P d) (hx : Level H x k) :
    gapValue H P d x θ =
      (2*k/n)*lambda P + ⟪traceless P,gapTensor H x θ⟫ ∧
    (2*k/n)*lambda P - anisotropy P*‖gapTensor H x θ‖ ≤ gapValue H P d x θ := by
  rw [h.equation_F12 hg ht hd,hx.2,sqRadius,add_sub_cancel_left]
  refine ⟨rfl,?_⟩
  have hi := (abs_le.mp (abs_real_inner_le_norm (traceless P) (gapTensor H x θ))).1
  rw [anisotropy]
  linarith only [hi]

end
end Leech24.ExteriorBounds
