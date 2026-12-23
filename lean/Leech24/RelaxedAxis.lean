import Leech24.MarginChoice

/-!
# A singled-out axis with possibly positive deformation
-/
namespace Leech24.Rigidity
noncomputable section
open Module
open scoped RealInnerProductSpace Classical




open Frame Frame.Standard Frame.Shell Extraction
variable {x y v w a : Space} {b : OrthonormalBasis Ax ℝ Space}
  {i j : Ax} {d r : Ax → ℝ} {f g : Space → ℝ} {n k : ℕ} {A : ℝ}
variable {s : Finset Ax}
variable {T : Space ≃L[ℝ] Space} {μ : ℝ} {L : Submodule ℤ Space}

open Finset
variable {K : ℝ}

open Real (sqrt)
variable {z u p : Space} {t : Ax → ℝ} {σ : ℝ}
open Cycles
variable {S : Strain T} {c : ℝ}

structure Lowest (t : Ax → ℝ) (i : Ax) (σ : ℝ) : Prop where
  first : t i = -σ
  ner : ∀ j, 0 ≤ t j + σ
  others : ∀ j, i ≠ j → σ ≤ t j

theorem EightBasis.lowest (h : EightBasis w b) (S : Strain T) :
    ∃ i σ, Lowest (changeQ T b) i σ := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image (changeQ T b) univ_nonempty
  refine ⟨i,-changeQ T b i,⟨by rw [neg_neg],fun j => ?_,fun j hij => ?_⟩⟩
  · linarith only [hi j (mem_univ _)]
  linarith only [h.cross S.pack hij,abs_nonneg ⟪T (b i),T (b j)⟫]

namespace Lowest

theorem lower (h : Lowest t i σ) (j : Ax) :
    σ + (if j=i then -2*σ else 0) ≤ t j := by
  split
  · subst j; rw [h.first]; linarith
  rename_i he; rw [add_zero]
  exact h.others _ (Ne.symm he)

theorem total (h : Lowest t i σ) (he : ∑ j, t j = 24*μ) : 22*σ ≤ 24*μ := by
  have hh := sum_le_sum (s := univ) (fun j _ => h.lower j)
  rw [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card Ax = 24 from Fintype.card_fin _,sum_ite_eq',if_pos (mem_univ _)] at hh
  push_cast at hh; linarith

theorem spare (h : Lowest t i σ) (he : ∑ j, t j = 24*μ) (hp : 0 < μ) (j : Ax) :
    21*σ + t j ≤ 24*μ := by
  by_cases hi : i = j
  · subst j; rw [h.first]
    linarith only [hp,h.total he]
  have hl (k : Ax) : σ + (if k=i then -2*σ else 0) +
      (if k=j then t j - σ else 0) ≤ t k := by
    by_cases hh : k = j
    · subst k; rw [if_neg (Ne.symm hi),if_pos rfl]; linarith
    rw [if_neg hh,add_zero]; exact h.lower _
  have hh := sum_le_sum (s := univ) (fun k _ => hl k)
  rw [he,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card Ax = 24 from Fintype.card_fin _,sum_ite_eq',if_pos (mem_univ _),
    sum_ite_eq',if_pos (mem_univ _)] at hh
  push_cast at hh; linarith


end Lowest

def Mild (_S : Strain T) (c : ℝ) :=
  CoversSq (T '' (Standard.Λ : Set Space)) (2 + 2*c)

theorem Mild.near (hc : Mild S c) (hw : w ∈ Standard.Λ) (x : Space) :
    ∃ y ∈ paritySet Standard.Λ w, q (T y - x) ≤ 8*(1+c) := by
  obtain ⟨_,⟨z,hz,rfl⟩,hd⟩ := hc ((1/2:ℝ) • (T w - x))
  refine ⟨w - (z+z),⟨Standard.Λ.sub_mem hw (Standard.Λ.add_mem hz hz),z,hz,by abel⟩,?_⟩
  rw [map_sub,map_add,show T w - (T z+T z) - x =
    (2:ℝ) • ((1/2:ℝ) • (T w - x) - T z) by module,q_smul]
  linarith

theorem Mild.short_axis (hc : Mild S c) (h : EightBasis w b)
    (hu : S.μ ≤ 1/20) (hl : c ≤ 0.00025) (hd : Lowest (changeQ T b) i σ) :
    0 ≤ σ + c := by
  obtain ⟨y,hy,hq⟩ := hc.near h.mem 0
  rw [sub_zero] at hq
  have hs : q y ≤ 8 := by
    by_contra! hh
    have he := mul_le_mul_of_nonneg_left (h.next hy hh)
      (show 0 ≤ 1-2.3*S.μ by linarith)
    linarith only [hu,he,S.uniform_lower y,hl,hq]
  obtain ⟨j,hj|hj⟩ := h.axes y ⟨hy,hs⟩
  · rw [hj,map_smul,q_smul,Real.sq_sqrt (by norm_num)] at hq
    have he := hd.ner j; unfold changeQ at he; linarith
  rw [hj,map_neg,q_neg,map_smul,q_smul,Real.sq_sqrt (by norm_num)] at hq
  have he := hd.ner j; unfold changeQ at he; linarith

end
end Leech24.Rigidity
