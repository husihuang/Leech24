import Leech24.MixedOrdinary

/-!
# Nearest representatives on the shortened code
-/
namespace Leech24.Mixed
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Finset
variable {C : BCode} {O : Finset Ax} {ℓ i j : Ax} {x y : Space} {c d : Word} {z v : ZVec}

def offset (i ℓ : Ax) (c : Word) : ZVec := -bits c - bits c ℓ • unitZ i

def lift (O : Finset Ax) (i ℓ : Ax) (c : Word) : Space :=
  g O i + (half c + iv (offset i ℓ c))

def Legal (i ℓ : Ax) (O : Finset Ax) (c : Word) (x : Space) :=
  ∃ z, 2 ∣ tot z - bits c ℓ ∧ x = g O i + (half c + iv z)

theorem parity (h : Golay C) (hc : c ∈ C) (i ℓ : Ax) :
    2 ∣ tot (offset i ℓ c) - bits c ℓ := by
  rw [offset,map_sub,map_neg,map_zsmul,tot_unitZ,smul_eq_mul,mul_one]
  have hw := h.doubly _ hc
  unfold wt at hw
  omega

theorem lift_zero (O : Finset Ax) (i ℓ : Ax) : lift O i ℓ 0 = g O i := by
  simp [lift,offset]

theorem lift_apply (O : Finset Ax) (i ℓ : Ax) (c : Word) (j : Ax) :
    lift O i ℓ c j =
      (if j ∈ Oᶜ then 1/4 else 0) - (bits c j:ℝ)/2 + if j = i then spin c ℓ/2 else 0 := by
  simp only [lift,offset,g,half,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    iv_at,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,bit_on,spin,unitZ,Pi.single_apply]
  split_ifs <;> push_cast <;> ring

namespace Data

variable (h : Data C O ℓ i)
include h

theorem inside_ne : ℓ ≠ i := by
  have ha := mem_compl.mp h.inside
  exact fun he => ha (he.symm ▸ h.outside)

theorem legal (hc : c ∈ C) : Legal i ℓ O c (lift O i ℓ c) :=
  ⟨_,parity h.toGolay hc i ℓ,rfl⟩

theorem legal_mem (hc : c ∈ C) (hx : Legal i ℓ O c x) : x ∈ h.N := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact Or.inr ⟨_,(gamma_iff _).mpr ⟨hc,hz⟩,rfl⟩

theorem coords (w : OnX C O) (j : Ax) :
    lift O i ℓ w.val j =
      if j ∈ Oᶜ then spin w.val j/4 else if j = i then spin w.val ℓ/2 else 0 := by
  rw [lift_apply]
  by_cases hj : j ∈ Oᶜ
  · have he : j ≠ i := fun he => mem_compl.mp hj (he.symm ▸ h.outside)
    rw [if_pos hj,if_neg he,if_pos hj,spin]
    ring
  have hz : bits w.val j = 0 :=
    (bits_cases _ _).resolve_right (fun he => hj (w.property.2 (mem_supp.mpr he)))
  rw [if_neg hj,if_neg hj,hz]
  simp

theorem left_coord (w : OnX C O) : lift O i ℓ w.val ℓ = spin w.val ℓ/4 := by
  rw [h.coords,if_pos h.inside]

theorem right_coord (w : OnX C O) : lift O i ℓ w.val i = spin w.val ℓ/2 := by
  rw [h.coords,if_neg (by simpa using h.outside : i ∉ Oᶜ),if_pos rfl]

theorem coord_sq (w : OnX C O) (j : Ax) :
    (lift O i ℓ w.val j)^2 =
      if j ∈ Oᶜ then 1/16 else if j = i then 1/4 else 0 := by
  rw [h.coords]
  split_ifs <;> rcases spin_cases w.val j with hj|hj <;>
    rcases spin_cases w.val ℓ with ht|ht <;> norm_num [hj,ht]

theorem lift_norm (w : OnX C O) : q (lift O i ℓ w.val) = 5/4 := by
  rw [← h.g_sq,q_coord,q_coord]
  apply sum_congr rfl
  intro j _
  have he := h.coord_sq (0:OnX C O) j
  rw [Submodule.coe_zero,lift_zero] at he
  rw [h.coord_sq,he]

end Data

end
end Leech24.Mixed
