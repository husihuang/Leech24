import Leech24.RawMoments

/-!
# Integer certificates for the three weighted Gram traces
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

variable {y₀ : I → Space} {a : I → ℝ} {E : I → I → ℝ} {p h : I}

variable {z : I → ℤ} {G : I → I → ℤ} {m : ℤ}

def scaled (z : I → ℤ) (m : ℤ) (i : I) : ℝ := (z i:ℝ) / m
def castMat (G : I → I → ℤ) (i j : I) : ℝ := G i j

theorem path_scaled (z : I → ℤ) (G : I → I → ℤ) (m : ℤ) (k : ℕ) (i j : I) :
    path (scaled z m) (castMat G) k i j = ((path z G k i j:ℤ):ℝ)/m^k := by
  induction k generalizing i j with
  | zero => simp [path,castMat]
  | succ k ih =>
    rw [path,path,Int.cast_sum,sum_div]
    apply sum_congr rfl
    intro l _
    rw [ih,scaled,castMat,Int.cast_mul,Int.cast_mul,pow_succ,div_eq_mul_inv,
      div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring

theorem closed_scaled (z : I → ℤ) (G : I → I → ℤ) (m : ℤ) (k : ℕ) :
    closed (scaled z m) (castMat G) k = ((closed z G k:ℤ):ℝ)/m^(k+1) := by
  rw [closed,closed,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [path_scaled,scaled,Int.cast_mul,pow_succ,div_eq_mul_inv,div_eq_mul_inv,
    div_eq_mul_inv,mul_inv]
  ring

structure Triplet where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def Traces (z : I → ℤ) (G : I → I → ℤ) :=
  Triplet.mk (closed z G 1) (closed z G 2) (closed z G 3)

def Triplet.toData (T : Triplet) (m : ℤ) : Data :=
  ⟨T.x/(m:ℝ)^2,T.y/(m:ℝ)^3,T.z/(m:ℝ)^4⟩

theorem checked_traces {T : Triplet} (h : Traces z G = T) (m : ℤ) :
    raw (scaled z m) (castMat G) = T.toData m := by
  rw [← h,raw,closed_scaled,closed_scaled,closed_scaled]
  rfl

end
end Leech24.Symmetry
