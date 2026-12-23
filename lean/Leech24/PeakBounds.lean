import Leech24.IntegralPeaks

/-!
# Bounding the numerator norm by the four greatest entries
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Finset
open Matrix
open scoped Matrix
open Real (sqrt)
variable {i j l m : Ax} {x y : Space} {p : Fin 4 → Ax} {z : ZVec}
  {g : Aut} {s : ℝ}


variable {f : Ax → ℕ} {e : Equiv.Perm Ax}

theorem Profile.relabel (h : Profile x f) (e : Equiv.Perm Ax) :
    ∑ i, (f (e i))^2 = 64 := (Equiv.sum_comp e (fun i => f i ^ 2)).trans h.2.2

theorem Profile.two (h : Profile x f) (e : Equiv.Perm Ax) :
    f (e 0)^2 + f (e 1)^2 ≤ 64 := by
  have he := h.relabel e
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at he
  change f (e 0)^2 + (f (e 1)^2 + ∑ i : Fin 22, f (e i.succ.succ)^2) = 64 at he
  omega

theorem Profile.low (h : Profile x f) (e : Equiv.Perm Ax) :
    f (e 0)^2 + 23*(f (e 0)%2) ≤ 64 := by
  have he := h.relabel e
  rw [Fin.sum_univ_succ] at he
  have hh (i : Fin 23) : f (e 0)%2 ≤ f (e i.succ)^2 := by
    rw [h.2.1 (e 0) (e i.succ)]
    have hl : f (e i.succ)%2 ≤ f (e i.succ) := Nat.mod_le _ _
    exact hl.trans (Nat.le_self_pow (by decide) _)
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  exact (Nat.add_le_add_left hs _).trans_eq he

theorem Profile.high (h : Profile x f) (hs : Antitone (f ∘ e)) :
    64 ≤ f (e 0)^2 + f (e 1)^2 + f (e 2)^2 + 21*f (e 3)^2 := by
  have he := h.relabel e
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at he
  have hh (i : Fin 21) : f (e i.succ.succ.succ) ^ 2 ≤ f (e 3)^2 :=
    Nat.pow_le_pow_left (hs (show (3:Ax) ≤ i.succ.succ.succ by
      change 3 ≤ i.val+1+1+1; omega)) 2
  have ht := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  change f (e 0)^2 + (f (e 1)^2 + (f (e 2)^2 +
    ∑ i : Fin 21, f (e i.succ.succ.succ)^2)) = 64 at he
  omega

theorem Profile.test (h : Profile x f) (hs : Antitone (f ∘ e))
    (hp : f (e 1) + f (e 2) + f (e 3) ≤ f (e 0)) :
    f (e 0) = 8 ∨
      (f (e 0) = 6 ∧ f (e 1) = 2 ∧ f (e 2) = 2 ∧ f (e 3) = 2) :=
  top_test ⟨_,h.bound (e 0)⟩ ⟨_,h.bound (e 1)⟩ ⟨_,h.bound (e 2)⟩ ⟨_,h.bound (e 3)⟩
    (hs (by decide : (2:Ax) ≤ 3)) (hs (by decide : (1:Ax) ≤ 2))
    (hs (by decide : (0:Ax) ≤ 1)) (h.2.1 _ _) (h.2.1 _ _) (h.2.1 _ _) hp (h.two e) (h.low e) (h.high hs)

end
end Leech24.Symmetry
