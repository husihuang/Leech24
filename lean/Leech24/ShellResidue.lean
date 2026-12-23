import Leech24.NearestLists
import Leech24.OuterLevel

/-!
# Three integer translates suffice in every coordinate for the short shell counts
-/
namespace Leech24.Counting
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset ExteriorBounds
variable {n r k K : ℕ} {C : ZVec} {x : Space} {b : ℤ} {c : Word}

abbrev Choice := Ax → Fin 3

/-- The centered representative is in [-2n,2n). -/
def lift₀ (n : ℕ) (r : ℤ) := -((r + 2*n) / (4*(n:ℤ)))
def remainder (n : ℕ) (r : ℤ) := (r + 2*n) % (4*(n:ℤ)) - 2*n
def centered (n : ℕ) (r : ℤ) (z : ℤ) := r + 4*(n:ℤ)*z
def move (j : Fin 3) : ℤ := if j = 0 then 0 else if j = 1 then 1 else -1
def extra (n : ℕ) (r : ℤ) (j : Fin 3) : ℕ :=
  if j = 0 then 0 else if j = 1 then (2*(n:ℤ)+remainder n r).toNat
  else (2*(n:ℤ)-remainder n r).toNat

theorem lift₀_eq (n : ℕ) (r : ℤ) :
    centered n r (lift₀ n r) = remainder n r := by
  rw [centered,lift₀,remainder,Int.emod_def]
  ring

theorem centered_bounds (hn : 0 < n) (r : ℤ) :
    -(2*(n:ℤ)) ≤ remainder n r ∧ remainder n r < 2*(n:ℤ) := by
  have hp : (0:ℤ) < 4*n := by omega
  have hh := Int.emod_nonneg (r+2*n) hp.ne'
  have he := Int.emod_lt_of_pos (r+2*n) hp
  unfold remainder
  omega

theorem translate_sq (hn : 0 < n) (r : ℤ) (j : Fin 3) :
    centered n r (lift₀ n r + move j)^2 =
      remainder n r ^ 2 + 8*(n:ℤ)*extra n r j := by
  have he := centered_bounds hn r
  rw [show centered n r (lift₀ n r + move j) = remainder n r + 4*(n:ℤ)*move j by
    rw [← lift₀_eq,centered,centered]; ring]
  fin_cases j <;> norm_num [move,extra,Int.toNat_of_nonneg (by omega : 0 ≤ 2*(n:ℤ)+remainder n r),
    Int.toNat_of_nonneg (by omega : 0 ≤ 2*(n:ℤ)-remainder n r)] <;> ring

theorem three_options (hn : 0 < n) (r z : ℤ)
    (hs : centered n r z ^ 2 < (6*(n:ℤ))^2) :
    ∃ j, z = lift₀ n r + move j := by
  have hu : centered n r z < 6*(n:ℤ) := by nlinarith
  have hl : -(6*(n:ℤ)) < centered n r z := by nlinarith
  have he : centered n r z = remainder n r + 4*(n:ℤ)*(z-lift₀ n r) := by
    rw [← lift₀_eq,centered,centered]; ring
  obtain ⟨ha,hb⟩ := centered_bounds hn r
  have h1 : z-lift₀ n r < 2 := by
    by_contra! he'
    linarith only [hu,he,ha,mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg n : (0:ℤ) ≤ n)]
  have h2 : -2 < z-lift₀ n r := by
    by_contra! he'
    linarith only [hl,he,hb,mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg n : (0:ℤ) ≤ n)]
  rcases (show z-lift₀ n r = 0 ∨ z-lift₀ n r = 1 ∨ z-lift₀ n r = -1 by omega) with h|h|h
  · exact ⟨0,by norm_num [move]; omega⟩
  · exact ⟨1,by norm_num [move]; omega⟩
  exact ⟨2,by norm_num [move]; omega⟩

theorem move_inj : Function.Injective move := by
  unfold Function.Injective; decide +kernel

end
end Leech24.Counting
