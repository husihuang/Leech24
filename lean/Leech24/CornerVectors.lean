import Leech24.EdgeForm

/-!
# Recovering the two Gram matrices directly from Euclidean sites
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Diagram

def Realizes (P : Diagram) (w : Node → E) :=
  ∀ i j, i ≠ j → q (w i - w j) = 2*(1+P.x i j)

omit [InnerProductSpace ℝ E] in
theorem realizes_off {w : Node → E} (P : Diagram) (h : P.x = edgeMatrix w) : P.Realizes w := by
  intro i j hij
  rw [h,edgeMatrix,if_neg hij]
  ring

theorem realizes_ofSites {w : Node → E} (hr : ∀ i, q (w i) ≤ 1)
    (hm : ∀ i j, i ≠ j → 2 ≤ q (w i-w j)) : (ofSites w hr hm).Realizes w :=
  realizes_off _ rfl

variable {P : Diagram} {w : Node → E} {i j k l : Node}

def vRay (P : Diagram) (w : Node → E) (i j : Node) :=
  P.vScale i j • (w j - w i)

def fromMid (w : Node → E) (i j k : Node) :=
  w k - (1/2:ℝ) • (w i + w j)

def eRay (P : Diagram) (w : Node → E) (i j k : Node) :=
  P.eScale i j k • fromMid w i j k

omit [InnerProductSpace ℝ E] in
theorem Realizes.diagonal (hw : P.Realizes w) (k l : Node) :
    q (w k-w l) = 2*(if l = k then 0 else 1+P.x k l) := by
  by_cases h : k = l
  · subst l; simp [q]
  · rw [if_neg (Ne.symm h),hw k l h]

theorem Realizes.vertex (hw : P.Realizes w) (hj : j ∈ others i) (hk : k ∈ others i) :
    P.vGram i j k = Vertex.C * ⟪P.vRay w i j,P.vRay w i k⟫ := by
  have h₁ := Ne.symm (mem_others.mp hj)
  have h₂ := Ne.symm (mem_others.mp hk)
  have hh := q_sub (w j-w i) (w k-w i)
  rw [sub_sub_sub_cancel_right,hw.diagonal,q_sub_comm (w j),hw i j h₁,
    q_sub_comm (w k),hw i k h₂] at hh
  rw [P.vGram_length h₁ h₂,vRay,vRay,real_inner_smul_left,real_inner_smul_right]
  linear_combination -(Vertex.C/2)*P.vScale i j*P.vScale i k*hh

theorem midpoint_norm (x y z : E) :
    q (z - (1/2:ℝ) • (x+y)) = (q (x-z)+q (y-z))/2-q (x-y)/4 := by
  rw [q_sub,q_smul,q_add,real_inner_smul_right,inner_add_right,q_sub,q_sub,q_sub,
    real_inner_comm z x,real_inner_comm z y]
  ring

theorem Realizes.mid_norm (hw : P.Realizes w) (h : i ≠ j) (hk : k ∈ rest i j) :
    q (fromMid w i j k) = 1.5-P.x i j/2+P.incident i j k := by
  obtain ⟨h₁,h₂⟩ := mem_rest.mp hk
  rw [fromMid,midpoint_norm,hw i k h₂.symm,hw j k h₁.symm,hw i j h,incident]
  ring

theorem Realizes.midpoint (hw : P.Realizes w) (h : i ≠ j)
    (hk : k ∈ rest i j) (hl : l ∈ rest i j) :
    P.eGram i j k l = ⟪fromMid w i j k,fromMid w i j l⟫ := by
  have hh := q_sub (fromMid w i j k) (fromMid w i j l)
  rw [hw.mid_norm h hk,hw.mid_norm h hl,
    show fromMid w i j k - fromMid w i j l = w k - w l from sub_sub_sub_cancel_right _ _ _,
    hw.diagonal] at hh
  unfold eGram
  by_cases he : l = k
  · subst l; rw [if_pos rfl,P.diag]; rw [if_pos rfl] at hh; linarith
  · rw [if_neg he]; rw [if_neg he] at hh; linarith

theorem Realizes.edge (hw : P.Realizes w) (h : i ≠ j)
    (hk : k ∈ rest i j) (hl : l ∈ rest i j) :
    scaleGram (P.eGram i j) (P.eScale i j) k l = ⟪P.eRay w i j k,P.eRay w i j l⟫ := by
  rw [scaleGram,eRay,eRay,real_inner_smul_left,real_inner_smul_right,hw.midpoint h hk hl]
  ring

end Diagram

end
end Leech24.Angle
