import Leech24.NearDelaunay

/-!
# Relaxed covering bound. Equality of all shared barycentric weights, including boundary points
-/
namespace Leech24.Tiling.Near
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Angle Set MeasureTheory
variable {w b a : Node → Space} {p r : Nodes} {L : Submodule ℤ Space}
  {x c z y : Space} {i j : Node}

def height (w : Node → Space) (p : Nodes) := ∑ i, p i * q (w i)

theorem sum_height (w : Node → Space) (hp : p ∈ stdSimplex ℝ Node) (c : Space) (d : ℝ) :
    ∑ i, p i * (q (c-w i) - d) =
      (q c - d) - 2*⟪c,bary w p⟫ + height w p := by
  have he (i) : p i * (q (c-w i) - d) =
      p i * (q c-d) - 2*⟪c,p i • w i⟫ + p i * q (w i) := by
    rw [q_sub,real_inner_smul_right]; ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2,one_mul,
    ← Finset.mul_sum,← inner_sum]
  rfl

theorem Legal.minimum (hw : Legal L w) (hb : Legal L b) (hp : p ∈ stdSimplex ℝ Node)
    (hr : r ∈ stdSimplex ℝ Node) (he : bary w p = bary b r) :
    height w p ≤ height b r ∧ (height w p = height b r → NoGain w p b r) := by
  obtain ⟨c,d,_,hc,hq,ht⟩ := hw.ball
  have hn (i : Node) (_ : i ∈ Finset.univ) : 0 ≤ r i * (q (c-b i)-d) :=
    mul_nonneg (hr.1 i) (sub_nonneg.mpr (hc _ (hb.mem i)))
  have hs : ∑ i, r i * (q (c-b i)-d) = height b r - height w p := by
    have hu := sum_height w hp c d
    simp only [hq,sub_self,mul_zero,Finset.sum_const_zero,he] at hu
    rw [sum_height b hr]
    linarith only [hu]
  refine ⟨sub_nonneg.mp (hs ▸ Finset.sum_nonneg hn),fun hy => ht p hp b r hr ?_ he.symm⟩
  rw [hy,sub_self] at hs
  intro j hj
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs j (Finset.mem_univ _)
  exact ⟨hb.mem j,sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hj)⟩

theorem Legal.common (hw : Legal L w) (hb : Legal L b) (hp : p ∈ stdSimplex ℝ Node)
    (hr : r ∈ stdSimplex ℝ Node) (he : bary w p = bary b r) :
    mass w p = mass b r := by
  obtain ⟨hl,ha⟩ := hw.minimum hb hp hr he
  obtain ⟨hu,hb⟩ := hb.minimum hw hr hp he.symm
  exact mass_eq (ha (le_antisymm hl hu)) (hb (le_antisymm hu hl))

theorem Legal.overlap (hw : Legal L w) (hb : Legal L b) (hx : x ∈ inside w)
    (hy : x ∈ inside b) : range w ⊆ range b := by
  obtain ⟨p,hp,ht,he⟩ := hx
  obtain ⟨r,hr,hs,hf⟩ := hy
  have hh := hw.common hb (p := p) (r := r) ⟨fun i => (hp i).le,ht⟩
    ⟨fun i => (hr i).le,hs⟩ (he.trans hf.symm)
  rintro _ ⟨i,rfl⟩
  by_contra hn
  have hz := congrFun hh (w i)
  rw [mass_at hw.ind.injective,mass_out hn] at hz
  exact (hp i).ne' hz

end
end Leech24.Tiling.Near
