import Leech24.CycleSupport

/-!
# Counting vertices and dihedral classes without identifying any two orbits
-/
namespace Leech24.Cycles.Vertices
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Finset
variable {n : ℕ} [NeZero n] {i j : Fin n} {p q r : Fin n → ℝ}
  {x y z : Fin n → ℤ} {V W : Ray n} {a b t : ℝ} {X : Atlas n} {u v : Turn n}

theorem code_minimal (h : Antichain X) (hx : x ∈ X.rays) (v : Turn n) :
    Minimal (codeRay (x ∘ turn v)) := by
  intro W hf ha hs
  obtain ⟨z,hz,u,hu⟩ := X.contains hf ha
  have he := (rigid h hz hx (Subset.trans hu hs)).2
  rwa [he] at hu

theorem listed (X : Atlas n) (hp : p ∈ (poly n).extremePoints ℝ) :
    ∃ z ∈ X.rays, ∃ v, point (z ∘ turn v) = p := by
  have ht : 0 < (ray p).a := by change (0:ℝ) < 12;norm_num
  obtain ⟨z,hz,v,hv⟩ := X.contains (feasible_iff.mpr hp.1) ht
  refine ⟨z,hz,v,(vertex_iff.mp hp).2 _ ?_ ?_⟩
  · rw [← feasible_iff,ray_point]
    exact (X.valid _ hz).feasible v
  rwa [ray_point]

theorem is_vertex (h : Antichain X) (h₀ : Vanishes X) (hx : x ∈ X.rays) (v : Turn n) :
    point (x ∘ turn v) ∈ (poly n).extremePoints ℝ := by
  have hf := (X.valid _ hx).feasible v
  rw [vertex_iff,← feasible_iff,ray_point]
  refine ⟨hf,?_⟩
  intro q hq hs
  apply ray_injective
  rw [ray_point]
  refine equal_of_minimal hf (feasible_iff.mpr hq) (by change (0:ℝ) < 12;norm_num)
    rfl (code_minimal h hx v) ?_ hs
  obtain ⟨i,hi⟩ := h₀ _ hx
  obtain ⟨j,rfl⟩ := (turn_bij v).2 i
  exact ⟨j,by simp [codeRay,hi]⟩

def orbit (z : Fin n → ℤ) := ((turns n).map fun v => z ∘ turn v).toFinset

def orbitSet (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {p | ∃ v, p = point z ∘ turn v}

def orbits (n : ℕ) [NeZero n] := {s : Set (Fin n → ℝ) |
    ∃ p ∈ (poly n).extremePoints ℝ, s = {q | ∃ v, q = p ∘ turn v}}

omit [NeZero n] in
theorem mem_orbit : z ∈ orbit x ↔ ∃ u, x ∘ turn u = z := by
  simp [orbit,in_turns]

theorem distinct_orbits (h : Antichain X) :
    Set.PairwiseDisjoint (↑X.rays.toFinset : Set (Fin n → ℤ)) orbit := by
  intro x hx y hy hne
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨u,hu⟩ := mem_orbit.mp hz
  obtain ⟨v,hv⟩ := mem_orbit.mp hz'
  exact hne (rigid h (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    (u := u) (v := v) (by rw [hu,hv])).1

theorem vertices (h : Antichain X) (h₀ : Vanishes X) :
    (poly n).extremePoints ℝ =
      point '' (↑(X.rays.toFinset.biUnion orbit) : Set (Fin n → ℤ)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨z,hz,v,rfl⟩ := listed X hp
    exact ⟨z ∘ turn v,mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr hz,
      mem_orbit.mpr ⟨v,rfl⟩⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
  obtain ⟨u,rfl⟩ := mem_orbit.mp hx
  exact is_vertex h h₀ (List.mem_toFinset.mp hz) u

theorem orbitSet_eq (x : Fin n → ℤ) (v : Turn n) : orbitSet (x ∘ turn v) = orbitSet x := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨w,hw⟩ := compose_turn v (undo u)
    refine ⟨w,?_⟩
    funext i
    have hh := hw (turn u i)
    rw [turn_cancel] at hh
    change point x (turn v (turn u i)) = point x (turn w i)
    rw [hh]
  rintro ⟨u,rfl⟩
  obtain ⟨w,hw⟩ := compose_turn (undo v) (undo u)
  refine ⟨w,?_⟩
  funext i
  have hh := hw (turn u i)
  rw [turn_cancel] at hh
  change point x (turn u i) = point x (turn v (turn w i))
  rw [hh]
  obtain ⟨j,hj⟩ := (turn_bij v).2 (turn u i)
  rw [← hj,turn_cancel]

theorem orbit_count (h : Antichain X) (h₀ : Vanishes X) :
    (orbits n).ncard = X.rays.toFinset.card := by
  have hi : Set.InjOn orbitSet (↑X.rays.toFinset : Set (Fin n → ℤ)) := by
    intro x hx y hy he
    let u : Turn n := (0,false)
    have hh : point x ∘ turn u ∈ orbitSet y := he ▸ (show point x ∘ turn u ∈ orbitSet x from ⟨u,rfl⟩)
    obtain ⟨v,hv⟩ := hh
    have hak : x ∘ turn u = y ∘ turn v := point_injective hv
    exact (rigid h (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
      (u := u) (v := v) (by rw [hak])).1
  have he : orbits n = orbitSet '' (↑X.rays.toFinset : Set (Fin n → ℤ)) := by
    ext s
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨z,hz,v,rfl⟩ := listed X hp
      exact ⟨z,List.mem_toFinset.mpr hz,(orbitSet_eq z v).symm⟩
    rintro ⟨z,hz,rfl⟩
    let v : Turn n := (0,false)
    exact ⟨_,is_vertex h h₀ (List.mem_toFinset.mp hz) v,(orbitSet_eq z v).symm⟩
  rw [he,Set.ncard_image_of_injOn hi,Set.ncard_coe_finset]

theorem vertex_count (h : Antichain X) (h₀ : Vanishes X) :
    ((poly n).extremePoints ℝ).ncard = ∑ z ∈ X.rays.toFinset, (orbit z).card := by
  rw [vertices h h₀,Set.ncard_image_of_injOn point_injective.injOn,Set.ncard_coe_finset,
    card_biUnion (distinct_orbits h)]

end
end Leech24.Cycles.Vertices
