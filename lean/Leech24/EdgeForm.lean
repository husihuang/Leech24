import Leech24.EdgeGram

/-!
# Quadratic forms on the remaining 23 coordinates
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


def compress (s : Finset Node) (u : Nodes) (i : Node) := if i ∈ s then u i else 0

def cutForm (s : Finset Node) (G : Edges) (u v : Nodes) :=
  ∑ i ∈ s, ∑ j ∈ s, G i j * u i * v j

theorem cutForm_eq (s : Finset Node) (G : Edges) (u v : Nodes) :
    cutForm s G u v = form G (compress s u) (compress s v) := by
  unfold form
  have he i j : compress s u i * compress s v j * G i j =
      if i ∈ s then (if j ∈ s then G i j * u i * v j else 0) else 0 := by
    by_cases h : i ∈ s <;> by_cases k : j ∈ s <;> simp [compress,h,k]
    ring
  simp only [he,← Finset.ite_sum_zero]
  simp [cutForm]

theorem compress_sq (s : Finset Node) (u : Nodes) :
    sqSum (compress s u) = ∑ i ∈ s, u i^2 := by
  simp [sqSum,compress,ite_pow]

def diagPlus (e : EdgeMom) (G : Edges) (i j : Node) :=
  (if j = i then (e.α-e.β)*G i i else 0) + e.β*G i j

def scaleGram (G : Edges) (u : Nodes) (i j : Node) := G i j * u i * u j

theorem cut_diag (e : EdgeMom) (s : Finset Node) (G : Edges) (u v : Nodes) :
    cutForm s (diagPlus e G) u v =
      (e.α-e.β)*(∑ k ∈ s, G k k * u k * v k) + e.β*cutForm s G u v := by
  rw [cutForm,cutForm,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he j : diagPlus e G i j * u i * v j =
      (if j = i then (e.α-e.β)*(G i i * u i * v i) else 0) +
      e.β*(G i j * u i * v j) := by
    by_cases h : j = i
    · subst j; rw [diagPlus,if_pos rfl,if_pos rfl]; ring
    · rw [diagPlus,if_neg h,if_neg h]; ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hi,← Finset.mul_sum]

theorem second_scaled (e : EdgeMom) (s : Finset Node) (G : Edges) (u : Nodes) :
    23*second s (e.α/23) (e.β/23) (scaleGram G u) =
      cutForm s (diagPlus e G) u u := by
  rw [cut_diag,second]
  unfold scaleGram cutForm
  ring

theorem cut_swap (s : Finset Node) {G : Edges} (h : ∀ i j, G i j = G j i) (u v : Nodes) :
    cutForm s G u v = cutForm s G v u := by
  rw [cutForm,cutForm,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]; ring

theorem cut_expand (s : Finset Node) {G : Edges} (h : ∀ i j, G i j = G j i)
    (u : Nodes) (r : ℝ) :
    cutForm s G (fun i => 1-r*u i) (fun i => 1-r*u i) =
      cutForm s G 1 1 - 2*r*cutForm s G u 1 + r^2*cutForm s G u u := by
  rw [show 2*r*cutForm s G u 1 =
      r*cutForm s G u 1 + r*cutForm s G 1 u by rw [← cut_swap s h u 1]; ring]
  simp only [cutForm,Pi.one_apply,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end
end Leech24.Angle
