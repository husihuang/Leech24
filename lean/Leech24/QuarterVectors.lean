import Leech24.TwoCosets

/-!
# All nearest quarter representatives, including both parities of a translation
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def quarter (d : Word) := (1/2:ℝ) • half 1 - half d
def NoNearest (N : Submodule ℤ Space) := ∀ d, quarter d ∉ N

variable {N : Submodule ℤ Space} {d : Word} {z : ZVec} {x : Space}

@[simp] theorem bits_one (i : Ax) : bits 1 i = 1 := by simp [bit_eq_one]

theorem quarter_double (d : Word) : quarter d + quarter d = half 1 - iv (bits d) := by
  rw [quarter,← two_smul ℝ,smul_sub,smul_smul,two_smul,half_double]
  norm_num

theorem quarter_at (d : Word) (i : Ax) :
    quarter d i = (1:ℝ)/4 - (bits d i : ℝ)/2 := by
  simp [quarter,half]; ring

theorem quarter_flip (d c : Word) :
    quarter d - quarter (d+c) = half c - iv (carry d c) := by
  have he := half_add d c
  unfold quarter
  rw [show half (d+c) = half d + half c - iv (carry d c) by rw [he,add_sub_cancel_right]]
  abel

theorem doubled_quarter {a : ZVec} (hx : x+x = half 1 + iv a) :
    ∃ z, x = quarter (red a) + iv z := by
  obtain ⟨z,hz⟩ := split_red a
  have he : iv a = iv (bits (red a)) + (iv z + iv z) := by
    conv => lhs; rw [hz,map_add,map_add]
  refine ⟨bits (red a)+z,twice_inj ?_⟩
  rw [hx,add_add_add_comm,quarter_double,map_add,he]
  abel

theorem Doubles.nearest (h : Doubles N) (hx : x ∈ N) (hf : Four x) :
    ∃ d z, x = quarter d + iv z := by
  obtain ⟨a,ha⟩ := h x hx hf
  exact ⟨red a,doubled_quarter ha⟩

theorem NoNearest.odd (h : NoNearest N) (hN : ExactGrid N)
    (hx : quarter d + iv z ∈ N) : Odd (tot z) := by
  rw [Int.odd_iff]
  by_contra! hv
  have ht := (hN z).mpr (by omega)
  exact h d (by simpa using N.sub_mem hx ht)

theorem NoNearest.translate (h : NoNearest N) (hN : ExactGrid N)
    (hx : quarter d + iv z ∈ N) (w : ZVec) :
    quarter d + iv w ∈ N ↔ Odd (tot w) := by
  rw [hN.competing _ hx,Int.odd_iff]
  have he := Int.odd_iff.mp (h.odd hN hx)
  omega

theorem NoNearest.common (h : NoNearest N) (hN : ExactGrid N)
    (hx : quarter d + iv z ∈ N) {c : Word} (hc : c ∈ code N) :
    quarter (d+c) + iv z ∈ N := by
  obtain ⟨u,hu⟩ := mem_code.mp hc
  have he : quarter (d+c) + iv (z-u-carry d c) = quarter d + iv z - (half c + iv u) := by
    rw [map_sub,map_sub,show quarter (d+c) = quarter d - (half c-iv (carry d c)) by
      rw [← quarter_flip]; abel]
    abel
  have hv : quarter (d+c) + iv (z-u-carry d c) ∈ N := by rw [he]; exact N.sub_mem hx hu
  exact (h.translate hN hv z).mpr (h.odd hN hx)

theorem NoNearest.half_in (h : NoNearest N) (hN : ExactGrid N)
    (hx : quarter d + iv z ∈ N) {c : Word} (hc : c ∈ code N) :
    half c - iv (carry d c) ∈ N := by
  rw [← quarter_flip]
  simpa using N.sub_mem hx (h.common hN hx hc)

end
end Leech24.Frame
