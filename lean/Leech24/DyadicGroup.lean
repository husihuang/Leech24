import Leech24.QuotientOptions

/-!
# Consequences of the order-four and order-eight tests for the quotient
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def Four (x : Space) := x+x ∉ grid ∧ (x+x)+(x+x) ∈ grid
def NoEight (N : Submodule ℤ Space) := ∀ x ∈ N, ¬Four (x+x)
def Doubles (N : Submodule ℤ Space) :=
  ∀ x ∈ N, Four x → ∃ z, x+x = half 1 + iv z

variable {G : Type*} [AddCommGroup G] {N : Submodule ℤ Space} {x y : Space}

theorem NoEight.step (h : NoEight N) (hx : x ∈ N)
    (he : (8:ℕ) • x ∈ grid) : (4:ℕ) • x ∈ grid := by
  have h4 : (4:ℕ) • x = (x+x)+(x+x) := by
    rw [show (4:ℕ) = 2+2 by decide,add_smul,two_smul]
  have h8 : (8:ℕ) • x = (x+x)+(x+x)+((x+x)+(x+x)) := by
    rw [show (8:ℕ) = 4+4 by decide,add_smul,h4]
  rw [h4]
  by_contra hn
  exact h x hx ⟨hn,h8 ▸ he⟩

theorem NoEight.reduce (h : NoEight N) (hx : x ∈ N) {n : ℕ}
    (he : (2^n*4:ℕ) • x ∈ grid) : (4:ℕ) • x ∈ grid := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    apply ih
    have hh := h.step (N.toAddSubgroup.nsmul_mem hx (2^n))
    rw [← mul_smul,← mul_smul,mul_comm 4] at hh
    apply hh
    rwa [show 8*2^n = 2^(n+1)*4 by ring]

theorem NoEight.exponent (h : NoEight N) (p : Projection grid N G)
    (hn : Nat.card G = 8192) (hx : x ∈ N) : (x+x)+(x+x) ∈ grid := by
  let v : N := ⟨x,hx⟩
  have he : (2^11*4:ℕ) • x ∈ grid := by
    change ((2^11*4:ℕ) • v).val ∈ grid
    rw [← p.kernel,map_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero]
    simpa only [hn] using addOrderOf_dvd_natCard (p.π v)
  have hh := h.reduce hx he
  rwa [show (4:ℕ) = 2+2 by decide,add_smul,two_smul] at hh

theorem Doubles.unique (h : Doubles N) (hN : ExactGrid N) (hx : x ∈ N)
    (hy : y ∈ N) (h₁ : Four x) (h₂ : Four y) : (x+x)-(y+y) ∈ grid := by
  obtain ⟨a,ha⟩ := h x hx h₁
  obtain ⟨b,hb⟩ := h y hy h₂
  rw [hN.torus (N.add_mem hx hx) (N.add_mem hy hy)]
  exact ⟨a-b,by rw [ha,hb,map_sub]; abel⟩

theorem NoEight.order_cases (h : NoEight N) (p : Projection grid N G)
    (hn : Nat.card G = 8192) (hx : x ∈ N) : x+x ∈ grid ∨ Four x :=
  or_iff_not_imp_left.mpr fun hc => ⟨hc,h.exponent p hn hx⟩

theorem NoEight.four_exists (h : NoEight N) (p : Projection grid N G)
    (hN : ExactGrid N) (hd : DistanceEight N) (hn : Nat.card G = 8192) :
    ∃ x ∈ N, Four x := by
  by_contra! hall
  have he : twoPart G = ⊤ := by
    ext g
    obtain ⟨x,rfl⟩ := p.onto g
    refine iff_of_true ?_ (AddSubgroup.mem_top _)
    change p.π x + p.π x = 0
    rw [← map_add,p.kernel]
    exact (h.order_cases p hn x.property).resolve_right (hall _ x.property)
  have hu := code_size hd
  rw [hN.code_card p,he,AddSubgroup.card_top,hn] at hu
  omega

end
end Leech24.Frame
