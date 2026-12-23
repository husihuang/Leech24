import Leech24.LexMaximum
import Leech24.ContactEnvelope

/-!
# Feasible exchanges of barycentric weights
-/
namespace Leech24.Tiling
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Set Metric Filter
open scoped Topology
variable {L : Submodule ℤ Space} {x c z v : Space} {t : ℝ}

variable {ι : Type*} [Fintype ι] {f : ι → Space} {u : ι → ℝ}

def plans (f : ι → Space) (x : Space) :=
  stdSimplex ℝ ι ∩ {u | (∑ i, u i • f i) = x}

structure Priority (f : ι → Space) (x : Space) (u : ι → ℝ) : Prop where
  valid : u ∈ plans f x
  first : First f Finset.univ (plans f x) u

theorem selected {s : Set Space} (hs : s.Finite) (hx : x ∈ convexHull ℝ s) :
    letI := hs.fintype
    ∃ u, Priority (fun i : s => i.val) x u := by
  letI := hs.fintype
  let g : s → Space := Subtype.val
  have hc : IsCompact (plans g x) :=
    (isCompact_stdSimplex s).inter_right (isClosed_eq
      (show Continuous (fun y : s → ℝ => ∑ i, y i • g i) by fun_prop) continuous_const)
  have hn : (plans g x).Nonempty := by
    rw [hs.convexHull_eq_image] at hx
    obtain ⟨u,hu,he⟩ := hx
    exact ⟨u,hu,by simpa only [LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply] using he⟩
  obtain ⟨u,hu,ht⟩ := first_exists (show Function.Injective g from Subtype.val_injective)
    Finset.univ hc hn
  exact ⟨u,hu,ht⟩

theorem small_step (hu : ∀ i, 0 ≤ u i) {d : ι → ℝ}
    (hd : ∀ i, u i = 0 → 0 ≤ d i) : ∃ t : ℝ, 0 < t ∧ ∀ i, 0 ≤ u i + t*d i := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ u i + t*d i := by
    apply eventually_all.mpr
    intro i
    rcases (hu i).eq_or_lt with h|h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg (hu i) (mul_nonneg (le_of_lt ht) (hd i h.symm))
    have hc : Continuous (fun t : ℝ => u i + t*d i) := by fun_prop
    have he : 0 < u i + 0*d i := by simpa using h
    filter_upwards [(hc.continuousAt.eventually (lt_mem_nhds he)).filter_mono nhdsWithin_le_nhds]
      with t ht using le_of_lt ht
  obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨t,ht',ht⟩

theorem Priority.step (h : Priority f x u) {d : ι → ℝ} (h₁ : ∑ i, d i = 0)
    (h₂ : ∑ i, d i • f i = 0) (hd : ∀ i, u i = 0 → 0 ≤ d i)
    (i : ι) (hi : ∀ j, key (f j) < key (f i) → d j = 0) : d i ≤ 0 := by
  obtain ⟨hp,he⟩ := h.valid
  obtain ⟨t,ht,hy⟩ := small_step hp.1 hd
  let y := fun k => u k + t*d k
  have ha : y ∈ plans f x := by
    refine ⟨⟨hy,?_⟩,?_⟩
    · simp only [y,Finset.sum_add_distrib,← Finset.mul_sum,h₁,hp.2,mul_zero,add_zero]
    · change ∑ k, y k • f k = x
      simp only [y,add_smul,Finset.sum_add_distrib,mul_smul,← Finset.smul_sum,h₂,smul_zero,add_zero]
      exact he
  have hh := h.first y ha i (Finset.mem_univ _) (fun k _ hk => by simp [y,hi k hk])
  change u i + t*d i ≤ u i at hh
  exact nonpos_of_mul_nonpos_right (by linarith) ht

end
end Leech24.Tiling
