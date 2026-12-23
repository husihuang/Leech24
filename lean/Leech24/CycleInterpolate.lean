import Leech24.EquationD5

/-!
# Repeated integration of a constant second difference on a cycle
-/
namespace Leech24.Intrusion
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open ExteriorBounds
variable {n r : ℕ} [NeZero n]

variable {A : Type*} [AddCommGroup A] {F : Fin n → A} {c : A}

def slope (F : Fin n → A) := F 1 - F 0

theorem fin_succ (t : ℕ) : Fin.ofNat n (t+1) = Fin.ofNat n t + 1 := by
  apply Fin.ext
  simp only [Fin.ofNat,Fin.val_add]
  simp [Nat.add_mod]

theorem slope_at (he : ∀ i, F (i+1)-F i - (F i-F (i-1)) = -c) (t : ℕ) :
    F ((Fin.ofNat n t)+1)-F (Fin.ofNat n t) = slope F - t • c := by
  induction t with
  | zero => rw [show Fin.ofNat n 0 = 0 from rfl]; simp [slope]
  | succ t ih =>
    rw [fin_succ,succ_nsmul]
    have hh := he ((Fin.ofNat n t)+1)
    rw [add_sub_cancel_right,ih] at hh
    rw [sub_eq_iff_eq_add.mp hh]
    abel

theorem interpolate (he : ∀ i, F (i+1)-F i - (F i-F (i-1)) = -c) (t : ℕ) :
    F (Fin.ofNat n t) = F 0 + t • slope F - t.choose 2 • c := by
  induction t with
  | zero => rw [show Fin.ofNat n 0 = 0 from rfl]; simp
  | succ t ih =>
    rw [fin_succ,sub_eq_iff_eq_add.mp (slope_at he t),ih,succ_nsmul,
      Nat.choose_succ_succ,Nat.choose_one_right,add_nsmul]
    abel

theorem slope_torsion (hf : Family r n)
    (he : ∀ i, F (i+1)-F i - (F i-F (i-1)) = -c) (hc : n • c = 0) :
    n • slope F = 0 := by
  have hd : n ∣ n.choose 2 := by
    rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨d,hd⟩ := hd
  have hh := interpolate he n
  rw [show Fin.ofNat n n = 0 by ext; simp [Fin.ofNat],hd,mul_comm,mul_smul,hc,smul_zero,sub_zero] at hh
  exact (add_left_cancel (hh.symm.trans (add_zero _).symm))

end
end Leech24.Intrusion
