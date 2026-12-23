import Leech24.WorstPoint

/-!
# Only squared distances four and six occur at an oversized hole
-/
namespace Leech24.Cover
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Shell

variable {C : BCode} {h : Golay C} {p x y z : Space} {r : ℝ}
variable {L : Submodule ℤ Space}

theorem contact_difference (hx : x ∈ contacts L p) (hy : y ∈ contacts L p) : x-y ∈ L := by
  have he := L.sub_mem (contacts_mem.mp hy).1 (contacts_mem.mp hx).1
  rwa [sub_sub_sub_cancel_left] at he

theorem compare_contact (hp : p ∈ Voronoi.cell L)
    (hx : x ∈ contacts L p) (hy : y ∈ contacts L p)
    (hz : SameClass L (x-y) z) :
    q (x-y) ≤ q z ∧ (q z = q (x-y) → ⟪z,x+y⟫ = 0) := by
  obtain ⟨w,hw,he⟩ := hz
  have ha : x-w ∈ offsets L p := by
    change p-(x-w) ∈ L
    rw [← sub_add]
    exact L.add_mem (contacts_mem.mp hx).1 hw
  have hb : y+w ∈ offsets L p := by
    change p-(y+w) ∈ L
    rw [← sub_sub]
    exact L.sub_mem (contacts_mem.mp hy).1 hw
  have hm : z = x-y-(w+w) := by rw [← he]; abel
  have h₁ : 4*q p ≤ q (z+(x+y)) := by
    rw [hm,show x-y-(w+w)+(x+y) = (x-w)+(x-w) by abel,q_double]
    exact mul_le_mul_of_nonneg_left (offset_min hp ha) (by norm_num)
  have h₂ : 4*q p ≤ q (z-(x+y)) := by
    rw [hm,show x-y-(w+w)-(x+y) = -((y+w)+(y+w)) by abel,q_neg,q_double]
    exact mul_le_mul_of_nonneg_left (offset_min hp hb) (by norm_num)
  have ht := q_parallelogram x y
  rw [(contacts_mem.mp hx).2,(contacts_mem.mp hy).2] at ht
  rw [q_add] at h₁
  rw [q_sub] at h₂
  exact ⟨by linarith,fun _ => by linarith⟩

theorem contact_gap (hp : p ∈ Voronoi.cell h.lattice) (hr : 2 < q p)
    (hx : x ∈ contacts h.lattice p) (hy : y ∈ contacts h.lattice p)
    (hn : x ≠ y) : q (x-y) < 8 := by
  have hm := contact_difference hx hy
  obtain ⟨hu,he⟩ := short_classes hm (fun _ _ hz => (compare_contact hp hx hy hz).1)
    (sub_ne_zero.mpr hn)
  apply lt_of_le_of_ne hu
  intro h8
  have ho : x+y ∈ (Submodule.span ℝ (slice h (x-y) 8 : Set Space))ᗮ := by
    rw [Voronoi.ortho_span]
    intro w hw
    obtain ⟨⟨_,hqw⟩,hww⟩ := mem_slice.mp hw
    exact (compare_contact hp hx hy hww).2 (hqw.trans h8.symm)
  rw [he h8,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at ho
  have ht := q_parallelogram x y
  rw [ho,q_zero,h8,(contacts_mem.mp hx).2,(contacts_mem.mp hy).2] at ht
  linarith

theorem contact_distance (hp : p ∈ Voronoi.cell h.lattice) (hr : 2 < q p)
    (hx : x ∈ contacts h.lattice p) (hy : y ∈ contacts h.lattice p) (hn : x ≠ y) :
    q (x-y) = 4 ∨ q (x-y) = 6 := by
  have hv := contact_difference hx hy
  have hl := min_lattice h _ hv (sub_ne_zero.mpr hn)
  have hu := contact_gap hp hr hx hy hn
  obtain ⟨k,hk⟩ := even_lattice h _ hv
  have h₁ : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ (k:ℝ) by linarith)
  have h₂ : k < 4 := by exact_mod_cast (show (k:ℝ) < 4 by linarith)
  interval_cases k <;> norm_num at hk <;> simp [hk]

end
end Leech24.Cover
