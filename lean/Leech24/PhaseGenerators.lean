import Leech24.GridVolume
import Leech24.Frobenius

/-!
# Four generators of the phase test lattice in Appendix I.3
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

abbrev Bin := ZMod 2
abbrev X := Bin × Bin × ZMod 4 × ZMod 3
abbrev H := Bin × Bin × Bin

def a := (1/2:ℝ) • (basisVec 0 + basisVec 1) + basisVec 23
def b := (1/2:ℝ) • (basisVec 1 + basisVec 2)
def c := (1/4:ℝ) • (basisVec 3 + basisVec 4) + (1/2:ℝ) • basisVec 23
def d := (1/3:ℝ) • (basisVec 3 + basisVec 5)
def r := (-1/2:ℝ) • (basisVec 3 + basisVec 4) + basisVec 23

def rep (x : X) :=
  (x.1.val:ℝ) • a + (x.2.1.val:ℝ) • b +
  (x.2.2.1.val:ℝ) • c + (x.2.2.2.val:ℝ) • d

theorem pair_grid (i j : Ax) : basisVec i + basisVec j ∈ grid := by
  rw [basisVec,basisVec,← map_add,iv_grid,map_add,tot_unitZ,tot_unitZ]
  decide

theorem a_grid : (2:ℝ) • a ∈ grid := by
  rw [a,smul_add,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,two_smul]
  exact grid.add_mem (pair_grid _ _) (pair_grid _ _)

theorem b_grid : (2:ℝ) • b ∈ grid := by
  rw [b,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
  exact pair_grid _ _

theorem c_grid : (4:ℝ) • c ∈ grid := by
  rw [c,smul_add,smul_smul,smul_smul,show (4:ℝ)*(1/4) = 1 by norm_num,one_smul,
    show (4:ℝ)*(1/2) = 2 by norm_num,two_smul]
  exact grid.add_mem (pair_grid _ _) (pair_grid _ _)

theorem d_grid : (3:ℝ) • d ∈ grid := by
  rw [d,smul_smul,show (3:ℝ)*(1/3) = 1 by norm_num,one_smul]
  exact pair_grid _ _

theorem carry {m : ℕ} [NeZero m] {v : Space} (hv : (m:ℝ) • v ∈ grid)
    (x y : ZMod m) : ∃ z ∈ grid,
      ((x+y).val:ℝ) • v = (x.val:ℝ) • v + (y.val:ℝ) • v + z := by
  have hd : (m:ℤ) ∣ ((x+y).val:ℤ) - x.val - y.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨k,hk⟩ := hd
  refine ⟨k • ((m:ℝ) • v),grid.smul_mem k hv,?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ,smul_smul,← add_smul,← add_smul]
  have ht : ((x+y).val:ℝ) - x.val - y.val = (m:ℝ) * k := by exact_mod_cast hk
  congr 1
  linarith only [ht]

theorem rep_add (x y : X) :
    ∃ z ∈ grid, rep (x+y) = rep x + rep y + z := by
  obtain ⟨u,hu,eu⟩ := carry (m := 2) (v := a) (by simpa using a_grid) x.1 y.1
  obtain ⟨v,hv,ev⟩ := carry (m := 2) (v := b) (by simpa using b_grid) x.2.1 y.2.1
  obtain ⟨w,hw,ew⟩ := carry (m := 4) (v := c) (by simpa using c_grid) x.2.2.1 y.2.2.1
  obtain ⟨t,ht,et⟩ := carry (m := 3) (v := d) (by simpa using d_grid) x.2.2.2 y.2.2.2
  refine ⟨u+v+w+t,grid.add_mem (grid.add_mem (grid.add_mem hu hv) hw) ht,?_⟩
  simp only [rep,Prod.fst_add,Prod.snd_add,eu,ev,ew,et]
  abel

theorem rep_zero : rep 0 = 0 := by simp [rep]

end
end Leech24.PhaseTest
