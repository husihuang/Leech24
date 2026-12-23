import Leech24.AxisDual
import Leech24.ShortReduction

/-!
# The mathematical inference from the finite certificates
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Real

structure ThreeTables : Prop where
  outer : ∀ {m : ℕ}, m ≤ 17 → Excluded ⟨3,(24-m,m,0),0⟩ 1024
  inner : ∀ {m t : ℕ}, 18 ≤ m → m ≤ 24 → m-3 ≤ t → t ≤ m →
    Excluded ⟨3,(24-m,m,0),t⟩ (2^(m-14))

def SevenTable := ∀ {n : Trip}, size3 n = 24 → Excluded ⟨7,n,0⟩ 1024

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {N : Submodule ℤ Space} {F : Space →ₗ[ℝ] V} {p : ℤ} {g : Space}
  {r : ZVec} {D : Parts} {σ : Finset Ax} {C : BCode} {t : ℕ}

theorem OddData.no_three (h : OddData N F 3 g r) (hb : 1024 ≤ Nat.card (code N))
    (ht : ThreeTables) : False := by
  obtain ⟨σ,he⟩ := orient_three r
  let m := (parts3 r).B.card
  have hu : m ≤ 24 := by simpa [Ax,m] using Finset.card_le_univ (parts3 r).B
  by_cases hl : m ≤ 17
  · apply h.inconsistent he le_rfl (t := 0) (Or.inl rfl) hb
    rw [size_three]
    exact ht.outer hl
  let C := Short (code N) (parts3 r).B
  have hm : 18 ≤ (parts3 r).B.card := Nat.lt_of_not_le hl
  obtain ⟨hs,hc⟩ := short_lengths h.dist hb hm
  apply h.inconsistent he (short_sub _ (parts3 r).B) (t := (effective C).card)
    (Or.inr ⟨rfl,short_effective _ _⟩)
    (shortening_bound hb (A := (parts3 r).B) (by omega))
  rw [size_three]
  exact ht.inner hm hu hs hc

theorem make_odd (hN : ExactGrid N) (hF : LargeImage N F) (hw : MetricWindow F)
    (hp : Small p) (hc : OddCase N p) :
    ∃ g r, OddData N F p g r := by
  obtain ⟨hs,_,g,hg,ho⟩ := hc
  obtain ⟨r,hr,he⟩ := ho.numerator
  have hm := ordinary_min hF hw.frob
  exact ⟨g,r,hp,hg,ho,hr,he,hN,code_distance hN hm hF hw.sum,hs,hm,hF,hw.toLayerControl⟩

variable {G : Type*} [AddCommGroup G] [Finite G]

theorem OddData.no_seven (h : OddData N F 7 g r) (P : Projection Leech24.Frame.grid N G)
    (hn : Nat.card G = 7168) (hc : Nat.card (code N) = 1024)
    (ha : ∀ i, ¬ Dual N ((2:ℝ) • basisVec i)) (ht : SevenTable) : False := by
  have hv (i : Ax) : ¬ 7 ∣ r i :=
    fun hi => ha i (dual_of_zero h.grid P hn hc h.mem h.order h.num hi)
  obtain ⟨σ,he⟩ := orient_seven hv
  exact h.inconsistent he le_rfl (t := 0) (Or.inl rfl) hc.ge (ht (parts7 r).sizes_sum)

variable [Fintype (twoPart G)]

theorem reduce_B1 (ht : ThreeTables) (ht' : SevenTable) (hN : ExactGrid N)
    (P : Projection Leech24.Frame.grid N G) (hl : 6144 < Nat.card G) (hu : Nat.card G < 10240)
    {d ℓ : ℕ} (hd : Fintype.card (twoPart G) = 2^d)
    (hℓ : P.lifts.radical.card = 2^ℓ) (hj : 20 ≤ d+ℓ)
    (hF : LargeImage N F) (hw : MetricWindow F)
    (ha : ∀ i, ¬ Dual N ((2:ℝ) • basisVec i)) :
    Nat.card G = 8192 ∧ MinSq (N : Set Space) 2 ∧ GoodCode N ∧
      ∃ a, ∀ x, x ∈ N ↔ √2 • signIso a x ∈ Leech (code N) := by
  rcases finite_reduction hN P hl hu hd hℓ hj hF hw.frob hw.sum with h|⟨hn,hc⟩|⟨_,hc⟩
  · exact h
  · obtain ⟨g,r,hh⟩ := make_odd hN hF hw (Or.inr rfl) hc
    exact False.elim (hh.no_seven P hn hc.2.1 ha ht')
  obtain ⟨g,r,hh⟩ := make_odd hN hF hw (Or.inl rfl) hc
  exact False.elim (hh.no_three hc.2.1.ge ht)

end
end Leech24.Frame
