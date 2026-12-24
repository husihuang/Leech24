import Leech24.SupportProof
import Mathlib.Analysis.Convex.Extreme

/-!
# Active coordinates characterize the extreme points of the cycle polyhedron
-/
namespace Leech24.Cycles.Vertices
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Finset
variable {n : ℕ} [NeZero n] {i j : Fin n} {p q r : Fin n → ℝ}
  {x y z : Fin n → ℤ} {V W : Ray n} {a b t : ℝ} {X : Atlas n} {u v : Turn n}

def poly (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  {p | ∀ i, 0 ≤ p i ∧ 0 ≤ 1 + lap p i}

def ray (p : Fin n → ℝ) : Ray n := ⟨12,fun i => 12*p i⟩

def point (z : Fin n → ℤ) (i : Fin n) : ℝ := (z i:ℝ)/12

omit [NeZero n] in
theorem ray_point (z : Fin n → ℤ) : ray (point z) = codeRay z := by
  have he : (fun i => 12*point z i) = fun i => (z i:ℝ) := by
    funext i;unfold point;ring
  rw [ray,he]
  rfl

omit [NeZero n] in
theorem ray_injective : Function.Injective (@ray n) := by
  intro p q h
  funext i
  have he : 12*p i = 12*q i := congrArg (fun v : Ray n => v.p i) h
  linarith

omit [NeZero n] in
theorem point_injective : Function.Injective (@point n) := by
  intro x y h
  funext i
  have hh := congrFun h i
  unfold point at hh
  exact_mod_cast (show (x i:ℝ) = (y i:ℝ) by linarith)

theorem ray_u (p : Fin n → ℝ) (i : Fin n) :
    (ray p).u i = 12*(1+lap p i) := by
  simp only [Ray.u,ray,lap]
  ring

theorem feasible_iff : (ray p).Feasible ↔ p ∈ poly n := by
  constructor
  · intro h i
    have ha : 0 ≤ 12*p i := h.1 i
    have hb := h.2 i
    rw [ray_u] at hb
    constructor <;> linarith
  intro h
  exact ⟨fun i => mul_nonneg (by norm_num : (0:ℝ) ≤ 12) (h i).1,
    fun i => by rw [ray_u];exact mul_nonneg (by norm_num) (h i).2⟩

theorem feasible_coord : p ∈ poly n ↔ ∀ k, 0 ≤ (ray p).coord k := by
  rw [← feasible_iff]
  exact ⟨Ray.coord_nn,fun h => ⟨fun i => h (false,i),fun i => h (true,i)⟩⟩

theorem affine (ha : a+b = 1) (p q : Fin n → ℝ) (k : Bool × Fin n) :
    (ray (a • p + b • q)).coord k = a*(ray p).coord k + b*(ray q).coord k := by
  rcases k with ⟨h,i⟩
  cases h
  · change 12*((a • p+b • q) i) = a*(12*p i)+b*(12*q i)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  change (ray _).u i = a*(ray p).u i + b*(ray q).u i
  rw [ray_u,ray_u,ray_u]
  simp only [lap,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [ha]

theorem convex : Convex ℝ (poly n) := by
  intro p hp q hq a b ha hb hs
  apply feasible_coord.mpr
  intro k
  rw [affine hs]
  exact add_nonneg (mul_nonneg ha (feasible_coord.mp hp k)) (mul_nonneg hb (feasible_coord.mp hq k))

theorem support_of_segment (_hp : p ∈ poly n) (hq : q ∈ poly n)
    (hr : r ∈ openSegment ℝ p q) : (ray p).active ⊆ (ray r).active := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hr
  intro k hk
  rw [Ray.mem_active,affine hab]
  exact add_pos_of_pos_of_nonneg (mul_pos ha (Ray.mem_active.mp hk))
    (mul_nonneg hb.le (feasible_coord.mp hq k))

theorem vertex_iff : p ∈ (poly n).extremePoints ℝ ↔ p ∈ poly n ∧
    ∀ q ∈ poly n, (ray q).active ⊆ (ray p).active → q = p := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro q hq hs
    obtain ⟨t,ht,hf,_⟩ := Ray.step (feasible_iff.mpr h.1) (W := ray q)
      (by change (0:ℝ) < 12;norm_num) (feasible_iff.mpr hq) hs
    have hn : 0 ≤ 1-t := by
      have he : 0 ≤ 12-t*12 := hf.level
      linarith
    have hm : (1-t) • p + t • q ∈ poly n :=
      convex h.1 hq hn ht.le (by ring)
    have hp : (1+t) • p + (-t) • q ∈ poly n := by
      apply feasible_coord.mpr
      intro k
      have he := Ray.coord_nn hf k
      rw [Ray.sub_coord] at he
      rw [affine (show 1+t + -t = 1 by ring)]
      linarith only [he,mul_nonneg ht.le (feasible_coord.mp h.1 k)]
    have he := h.2 hm hp (by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring)
    funext i
    have hh := congrFun he i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    apply mul_left_cancel₀ ht.ne'
    linarith
  exact fun h => ⟨h.1,fun _ ha _ hb he => h.2 _ ha (support_of_segment ha hb he)⟩

end
end Leech24.Cycles.Vertices
