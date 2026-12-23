import Leech24.PairMarks

/-!
# A four-site interval of unmarked positions in a second-shell configuration
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

variable {i j : Fin n} {a b : Fin r} {m m' : Fin r → Fin n → ℕ}

def Compact (r n : ℕ) : Prop := (r=4 ∧ n=7) ∨ (r=3 ∧ n=9)

omit [NeZero n] [NeZero r] in
theorem Compact.family (h : Compact r n) : Family r n :=
  h.elim Or.inl (fun hh => Or.inr (Or.inl hh))

theorem Compact.gap (h : Compact r n) (hg : IsGram H.y) (hx : Level H x 2) :
    ∃ a i, ⟪x,H.y a i⟫ = 2/(n:ℝ) ∧ ⟪x,H.y a (i+1)⟫ = 2/(n:ℝ) ∧
      ⟪x,H.y a (i+2)⟫ = 2/(n:ℝ) ∧ ⟪x,H.y a (i+3)⟫ = 2/(n:ℝ) := by
  obtain ⟨m,hm,he⟩ := indices hx
  have hq := reconstruct_norm h.family hg m
  rw [reconstruct_eq h.family hg (k := 2) (m := m) hm he,hx.2] at hq
  have ht : ∃ a i, run4 (m a) i := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · by_contra! hn
      have hh (a : Fin 4) : 12*(7:ℝ)*rowEnergy (m a) ≤ 48 := by
        obtain ⟨i,j,hij⟩ := pair_form (hm a)
        have hu := (pair7 i j).resolve_left (by rw [← hij]; exact not_exists.mpr (hn a))
        have hv := pair_energy i j
        simp only [Nat.cast_ofNat] at hv
        rw [hij,hv]
        exact_mod_cast hu
      have hs := sum_le_sum (s := univ) fun a _ => hh a
      rw [← mul_sum,← hq] at hs
      norm_num [sqRadius] at hs
    obtain ⟨i,j,hij⟩ := pair_form (hm 0)
    exact ⟨0,by rw [hij]; exact pair9 i j⟩
  obtain ⟨a,i,h1,h2,h3,h4⟩ := ht
  exact ⟨a,i,by simp [he,h1],by simp [he,h2],by simp [he,h3],by simp [he,h4]⟩

end
end Leech24.Intrusion
