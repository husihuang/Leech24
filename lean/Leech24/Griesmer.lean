import Leech24.ResidualCode

/-!
# Griesmer’s bound for residual binary codes of arbitrary dimension
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C : BCode} {a : Word} {d m : ℕ}

def BinaryMin (C : BCode) (d : ℕ) :=
  ∀ x ∈ C, x ≠ 0 → d ≤ (supp x).card

theorem residual_min (hm : Minimal C a) (hd : BinaryMin C d) :
    BinaryMin (residual C a) ((d+1)/2) := by
  rintro _ ⟨x,rfl⟩ hn
  change trim (supp a)ᶜ x.val ≠ 0 at hn
  have hx : x.val ≠ 0 := by
    intro h
    apply hn
    ext i
    simp [trim,h]
  have ht : x.val+a ≠ 0 := by
    rw [Ne,add_inj_zero]
    intro h
    refine hn (supp_inj ?_)
    rw [h,trim_supp,supp_zero]
    exact Finset.disjoint_iff_inter_eq_empty.mp disjoint_compl_right
  have hu := hm.2.2 _ x.property hx
  have hv := hm.2.2 _ (C.add_mem x.property hm.1) ht
  have he := wt_add x.val a
  simp only [wt_card,meet_card] at he
  have hq := width_partition x.val (supp a)
  have hc := hd a hm.1 hm.2.1
  change _ ≤ (supp (trim (supp a)ᶜ x.val)).card
  rw [trim_weight]
  change (supp x.val ∩ supp a).card + width x.val (supp a)ᶜ = _ at hq
  omega

def requiredLength : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,d => d + requiredLength m ((d+1)/2)

theorem griesmer (hb : 2^m ≤ Nat.card C) (hd : BinaryMin C d) :
    requiredLength m d ≤ (effective C).card := by
  induction m generalizing C d with
  | zero => simp [requiredLength]
  | succ m ih =>
    rw [pow_succ] at hb
    obtain ⟨a,ha⟩ := minimal_exists (C := C) (by
      have : 0 < 2^m := by positivity
      omega)
    have hl := residual_length ha
    have hh := residual_size ha
    have he := hd a ha.1 ha.2.1
    have hs := ih (C := residual C a) (by omega) (residual_min ha hd)
    rw [requiredLength]
    omega

theorem length_one (m : ℕ) : requiredLength m 1 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 1 + requiredLength m 1 = m+1
    rw [ih,add_comm]

theorem length_eight (hm : 3 ≤ m) : requiredLength m 8 = m+11 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 3]
  change 8+(4+(2+requiredLength i 1)) = _
  rw [length_one]
  omega

theorem griesmer_eight {N : Submodule ℤ Space} (hd : DistanceEight N)
    (hC : C ≤ code N) (hm : 3 ≤ m) (hb : 2^m ≤ Nat.card C) :
    m+11 ≤ (effective C).card := by
  rw [← length_eight hm]
  exact griesmer hb (fun _ hx hn => supp_size hd (hC hx) hn)

end
end Leech24.Frame
