import Leech24.PolarCalculus

/-!
# The homogeneous Gegenbauer kernel in dimension twenty-four
-/
namespace Leech24.Zonal
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame MvPolynomial

/-- Positive normalization by the rising factorial 22 · 23 · ... . -/
def solid (x : Space) : ℕ → Poly
  | 0 => 1
  | 1 => (↑(22:ℕ):Poly) * lin x
  | n+2 => (↑(2*n+24:ℕ):Poly) * (lin x * solid x (n+1)) -
      (↑((n+1)*(n+22):ℕ):Poly) * (rad * solid x n)

theorem solid_hom (x : Space) (n : ℕ) : Hom n (solid x n) := by
  induction n using Nat.twoStepInduction
  · rw [solid]; exact Hom.one
  · rw [solid]
    have hl : Hom 1 (lin x) := by simpa only [mul_one] using Hom.one.lin_mul x
    exact hl.nat _
  · rename_i n ha hb
    rw [solid]
    exact ((hb.lin_mul x).nat _).sub (ha.rad_mul.nat _)

theorem solid_step (x : Space) (hx : q x = 1) (n : ℕ) :
    solid x (n+1) = (2*(n:Poly)+22)*(lin x*solid x n) - rad*direction x (solid x n) ∧
    direction x (solid x (n+1)) = (↑((n+1)*(n+22):ℕ):Poly)*solid x n := by
  induction n with
  | zero =>
    have hz : direction x 1 = 0 := by simp [direction]
    rw [solid,solid,direction_nat,direction_lin,hx,map_one,hz]
    push_cast
    constructor <;> ring
  | succ n ih =>
    constructor
    · rw [solid,ih.2]
      push_cast; ring
    · rw [solid,direction_sub,direction_nat,direction_nat,direction_mul,direction_mul,
        direction_lin,hx,map_one,direction_rad,ih.2]
      push_cast
      have he := ih.1
      calc
        _ = (2*(n:Poly)+24)*solid x (n+1) + ((n:Poly)+1)*(n+22)*
              ((2*(n:Poly)+22)*(lin x*solid x n)-rad*direction x (solid x n)) := by ring
        _ = _ := by rw [← he]; ring

theorem solid_harmonic (x : Space) (hx : q x = 1) (n : ℕ) : lap (solid x n) = 0 := by
  induction n using Nat.twoStepInduction
  · rw [solid]; simp [lap]
  · rw [solid,lap_nat,lap_lin,mul_zero]
  · rename_i n ha hb
    rw [solid,lap_sub,lap_nat,lap_nat,lap_lin_mul,lap_rad_mul,
      (solid_step x hx n).2,ha,hb,(solid_hom x n).degree]
    push_cast
    ring

end
end Leech24.Zonal
