import Leech24.CodeTorsion

/-!
# The two congruences in (B0a) in integer coordinates
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {N : Submodule ℤ Space} {p k : ℤ} {a r z : ZVec}

def numerator (p k : ℤ) (r : ZVec) (c : Word) (z : ZVec) : ZVec :=
  (2*k) • r + p • bits c + (2*p) • z

def residue (p k : ℤ) (r : ZVec) (c : Word) (i : Ax) :=
  2*k*r i + p*bits c i

def CoordOK (p k : ℤ) (r : ZVec) (c : Word) (a : ZVec) :=
  ∀ i, 2*p ∣ a i - residue p k r c i

def Legal (p k : ℤ) (r : ZVec) (c : code N) (a : ZVec) :=
  CoordOK p k r c.val a ∧ 4 ∣ tot a - 2*height c

theorem numerator_at (p k : ℤ) (r : ZVec) (c : Word) (z : ZVec) (i : Ax) :
    numerator p k r c z i = 2*k*r i + p*bits c i + 2*p*z i := by
  simp [numerator]

theorem numerator_sum (p k : ℤ) (r : ZVec) (c : Word) (z : ZVec) :
    tot (numerator p k r c z) = 2*k*tot r + p*wt c + 2*p*tot z := by
  rw [numerator,map_add,map_add,map_zsmul,map_zsmul,map_zsmul]
  simp only [smul_eq_mul,wt]

theorem coords_num {c : Word} :
    CoordOK p k r c a ↔ ∃ z, a = numerator p k r c z := by
  constructor
  · intro h
    choose w hw using h
    refine ⟨w,funext fun i => ?_⟩
    rw [numerator_at,← hw]
    unfold residue
    ring
  · rintro ⟨w,rfl⟩ i
    exact ⟨w i,by rw [numerator_at,residue]; ring⟩

theorem odd_mod4 (hp : Odd p) (hr : 2 ∣ tot r) (k : ℤ)
    (c : code N) (hc : 2 ∣ wt c.val) (z : ZVec) :
    4 ∣ tot (numerator p k r c.val z) - 2*height c ↔
    2 ∣ tot z - offsetInt c := by
  obtain ⟨t,rfl⟩ := hp
  obtain ⟨b,hb⟩ := hr
  have hw : wt c.val = 2*(wt c.val/2) := by omega
  have he : tot (numerator (2*t+1) k r c.val z) - 2*height c =
      4*(k*b+t*(wt c.val/2)+t*tot z)+2*(tot z-offsetInt c) := by
    rw [numerator_sum,hb,height]
    linear_combination (2*t+1)*hw
  rw [he]
  omega

theorem ExactGrid.legal_num (hN : ExactGrid N) (hp : Odd p) (hr : 2 ∣ tot r) (k : ℤ)
    (c : code N) (z : ZVec) :
    Legal p k r c (numerator p k r c.val z) ↔ half c.val + iv z ∈ N := by
  rw [Legal,and_iff_right (coords_num.mpr ⟨z,rfl⟩),odd_mod4 hp hr k c (hN.even_wt c.property),
    hN.offset_iff]

theorem num_scale {g : Space} (hg : p • g = iv r) (k : ℤ) (c : Word) (z : ZVec) :
    (2*p) • (k • g + half c + iv z) = iv (numerator p k r c z) := by
  have hc : (2*p) • half c = p • iv (bits c) := by
    rw [mul_comm,mul_smul,two_smul,half_double]
  rw [smul_add,smul_add,hc,numerator,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,
    ← hg,← mul_smul,← mul_smul]
  rw [show 2*p*k = 2*k*p by ring]

end
end Leech24.Frame
