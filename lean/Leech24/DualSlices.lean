import Leech24.DualBalance

/-!
# A nonzero dual vector is outside the Voronoi cell

The section at a half-integral height may initially have any
half-integral offset. The estimate is insensitive to that offset.
At height 3/2 the case of equality would force a 24-point set
at squared covering distance 2, contradicting the farthest-point count.
-/
namespace Leech24
noncomputable section
open Module Voronoi
open scoped RealInnerProductSpace Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {L : Submodule ℤ V} {p y : V}

theorem Voronoi.shrink (hp : p ∈ cell L) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    t • p ∈ cell L := by
  intro x hx
  rw [real_inner_smul_left, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hp x hx) h₀).trans
    (mul_le_of_le_one_left (q_nonneg _) h₁)

theorem Dual.half_gap {a : ℝ} (ht : integral (a-1/2)) (hy : Dual L y) (x : V) (hx : x ∈ L) :
    1/4 ≤ (⟪y,x⟫ - a)^2 := by
  obtain ⟨n, hn⟩ := (hy x hx).sub ht
  rcases (show n ≤ 0 ∨ 1 ≤ n by omega) with h | h
  · have hle : (n : ℝ) ≤ 0 := by exact_mod_cast h
    have h' : ⟪y,x⟫ - a ≤ -(1/2) := by linarith
    nlinarith
  · have hle : 1 ≤ (n : ℝ) := by exact_mod_cast h
    have h' : 1/2 ≤ ⟪y,x⟫ - a := by linarith
    nlinarith

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem Voronoi.nearest (L : Submodule ℤ V) [DiscreteTopology L] (p : V) :
    ∃ x ∈ L, p-x ∈ cell L := by
  let S := {v : V | p-v ∈ L}
  have hf : FiniteBalls S := by
    intro R
    refine ((finite_balls L (2*(q p+R))).image (fun x => p-x)).subset ?_
    rintro v ⟨hv, hq⟩
    exact ⟨p-v, ⟨hv, by linarith [q_parallelogram p v, q_nonneg (p+v)]⟩, sub_sub_cancel p v⟩
  obtain ⟨v, hv, hm⟩ := hf.exists_min ⟨p, by simp [S]⟩
  refine ⟨p-v, hv, ?_⟩
  rw [sub_sub_cancel, near_iff]
  intro x hx
  exact hm _ (show p-(v-x) ∈ L by rw [← sub_add]; exact L.add_mem hv hx)

namespace Dual
theorem section_bound (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hy : Dual L y) {a : ℝ} (ht : integral (a-1/2))
    (hs : (slice L y a).Nonempty) :
    ∃ p ∈ cell L, 24 ≤ (active L p).ncard ∧
      a^2 + (((active L p).ncard : ℝ) - 1)*(1/4) ≤ 2*q y*q p := by
  obtain ⟨p,hp,_⟩ := max_at_vertex hc hs 0
  have hn := vertex_count hc hp
  rw [hd] at hn
  refine ⟨p,hp.1.1,hn,?_⟩
  have hf := active_finite hc hp.1.1
  let s := hf.toFinset
  have hmem (v : V) : v ∈ s ↔ v ∈ active L p := Set.Finite.mem_toFinset _
  have hh := heights_two_sides hm (q_nonneg p) (cell_bound hc hp.1.1) s p y
    (fun v hv => by
      obtain ⟨hv',he⟩ := active_iff.mp ((hmem _).mp hv)
      exact ⟨hv',he.le⟩)
  rw [Set.ncard_eq_toFinset_card _ hf]
  refine le_trans (sum_distinguished s ((hmem _).mpr (active_zero L p)) _
    ?_ ?_) hh
  · rw [inner_sub_right, inner_zero_right, zero_sub, neg_sq, hp.1.2]
  · intro x hx
    rw [inner_sub_right, hp.1.2]
    exact half_gap ht hy _ ((hmem _).mp hx).1

omit [FiniteDimensional ℝ V] [DiscreteTopology L] in
theorem at_height (hy : y ≠ 0) (a : ℝ) : ⟪y,(a/q y) • y⟫ = a := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ _ (q_pos hy).ne'

theorem coarse_min (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hy : Dual L y) (hne : y ≠ 0) :
    1.5 ≤ q y := by
  obtain ⟨x,hx,hp⟩ := nearest L (((1/2 : ℝ)/q y) • y)
  have he : ⟪y, ((1/2 : ℝ)/q y) • y - x⟫ = 1/2 - ⟪y,x⟫ := by
    rw [inner_sub_right, at_height hne]
  have ht : integral ((1/2-⟪y,x⟫)-1/2) := by
    obtain ⟨n,hn⟩ := hy x hx
    exact ⟨-n, by rw [hn, Int.cast_neg]; ring⟩
  obtain ⟨p,hp',hn,hh⟩ := section_bound hd hm hc hy ht ⟨_,hp,he⟩
  have hn' : (24 : ℝ) ≤ (active L p).ncard := by exact_mod_cast hn
  have hgap := half_gap ht hy 0 L.zero_mem
  rw [inner_zero_right, zero_sub, neg_sq] at hgap
  linarith [mul_le_mul_of_nonneg_left (cell_bound hc hp') (q_nonneg y)]

theorem outside_cell (hd : finrank ℝ V = 24) (hm : MinSq (L : Set V) 4)
    (hc : CoversSq (L : Set V) 2) (hy : Dual L y) (hne : y ≠ 0) : y ∉ cell L := by
  intro hyc
  have hq := coarse_min hd hm hc hy hne
  have hle := cell_bound hc hyc
  have ht : integral ((3/2 : ℝ)-1/2) := ⟨1, by norm_num⟩
  have hpt : (slice L y (3/2)).Nonempty := by
    have hpos := q_pos hne
    exact ⟨_, shrink hyc (by positivity : 0 ≤ (3/2)/q y)
      ((div_le_one hpos).mpr (by linarith)), at_height hne _⟩
  obtain ⟨p,hp,hn,hh⟩ := section_bound hd hm hc hy ht hpt
  have hn' : (24 : ℝ) ≤ (active L p).ncard := by exact_mod_cast hn
  have hbound := mul_le_mul_of_nonneg_right hle (q_nonneg p)
  have he : q p = 2 := by linarith [cell_bound hc hp]
  have hm' := farthest_count hc hp he
  rw [hd] at hm'
  have hn'' : (25 : ℝ) ≤ (active L p).ncard := by exact_mod_cast hm'
  linarith

end Dual
end
end Leech24
