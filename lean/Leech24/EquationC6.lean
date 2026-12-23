import Leech24.WeightedArrays

/-!
# The four exact finite-group moment identities of (C6)
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {g : Aut} {H : Bil} {A B C D : ℝ}

variable {X : Ax → Aut → ℝ}

structure Moments (d : Ax → ℝ) (p₂ p₃ p₄ : ℝ) (f : Aut → ℝ) : Prop where
  first : av f = 0
  second : av (fun g => f g ^ 2) = kSecond d * p₂
  third : av (fun g => f g ^ 3) = kThird d * p₃
  fourth : av (fun g => f g ^ 4) = 3*kPair d*p₂^2 + kFourth d*p₄

theorem stat1 (b u : OB) (hd : ∑ i, d i = 0) (w : Ax → ℝ) :
    av (stat (diagonals (bil b d) u) w) = 0 := by
  have hh (i) : av (diagonals (bil b d) u i) = 0 := by
    have hx := diagonal_moment b u d (by decide : 1 ≤ 4) i
    simpa [single_first,hd] using hx
  unfold stat
  rw [← eval_av w (diagonals (bil b d) u)]
  simp [evalW,hh]

/-- With eigenvalues d in the frame b and eigenvalues w in the frame u,
the variable is the trace of the product of the two forms after a
uniform automorphism has been applied to u. -/
theorem moments (b u : OB) (hd : ∑ i, d i = 0) (hw : ∑ i, w i = 0) :
    Moments d (specPow w 2) (specPow w 3) (specPow w 4)
      (stat (diagonals (bil b d) u) w) :=
  ⟨stat1 b u hd w,stat2 b u hd hw,stat3 b u hd hw,stat4 b u hd hw⟩

theorem equation_C6 (b u : OB) (hd : ∑ i, d i = 0) (hw : ∑ i, w i = 0) :
    let ξ := stat (diagonals (bil b d) u) w
    av ξ = 0 ∧ av (fun g => ξ g^2) = specPow d 2 * specPow w 2 / 299 ∧
    av (fun g => ξ g^3) = cThree * specPow d 3 * specPow w 3 ∧
    av (fun g => ξ g^4) = 3*specPow d 2^2*specPow w 2^2/(299*(299+2)) +
      cFour*(specPow d 4 - alpha*specPow d 2^2)*(specPow w 4 - alpha*specPow w 2^2) := by
  have hh := moments b u hd hw
  exact ⟨hh.first,hh.second.trans (by rw [kSecond,div_mul_eq_mul_div]),
    hh.third,hh.fourth.trans (k4_formula _ _ _)⟩

end
end Leech24.Symmetry
