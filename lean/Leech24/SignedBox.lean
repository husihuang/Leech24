import Leech24.LiftCriterion
import Mathlib.Data.Fintype.Pi

/-!
# The signed coordinate box, exact truncation and layer bijection
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



def Small (p : ℤ) := p = 3 ∨ p = 7
def cutoff (p : ℤ) : ℕ := if p = 3 then 64 else 352
def radius (p : ℤ) : ℤ := if p = 3 then 8 else 18

variable {N : Submodule ℤ Space} {p k : ℤ} {g x : Space} {r a : ZVec} {n : ℕ}

theorem Small.odd (h : Small p) : Odd p := by
  rw [Int.odd_iff]
  rcases h with rfl|rfl <;> norm_num

theorem normNum_nonneg (a : ZVec) : 0 ≤ normNum a := by
  rw [normNum_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

def energy (a : ZVec) := (normNum a).toNat

theorem energy_int (a : ZVec) : (energy a:ℤ) = normNum a :=
  Int.toNat_of_nonneg (normNum_nonneg a)

def level (p : ℤ) (x : Space) := ((2*p:ℤ):ℝ)^2 * q x

theorem energy_eq (hp : Odd p) (a : ZVec) : level p (divide p a) = (energy a:ℝ) := by
  rw [level,norm_divide hp,← energy_int]
  simp

theorem cutoff_iff (hp : Small p) (a : ZVec) :
    q (divide p a) < 9/5 ↔ energy a ≤ cutoff p := by
  have he := energy_eq hp.odd a
  have hh : q (divide p a) < 9/5 ↔ 5*(energy a:ℝ) < 36*(p:ℝ)^2 := by
    rw [← he,level]
    push_cast
    have hx : 0 < (p:ℝ)^2 := by rcases hp with rfl|rfl <;> norm_num
    constructor
    · intro h
      linarith [mul_lt_mul_of_pos_left h hx]
    · intro h
      apply lt_of_mul_lt_mul_left _ hx.le
      linarith
  rw [hh]
  rcases hp with rfl|rfl <;> norm_num [cutoff] <;> norm_cast <;> omega

def coordinateBox (p k : ℤ) (r : ZVec) (c : Word) (i : Ax) :=
  (Finset.Icc (-(radius p)) (radius p)).filter fun x => 2*p ∣ x - residue p k r c i

def box (p k : ℤ) (r : ZVec) (c : Word) : Finset ZVec :=
  Fintype.piFinset (coordinateBox p k r c)

def allowed (p k : ℤ) (r : ZVec) (c : code N) (n : ℕ) :=
  (box p k r c.val).filter fun a => energy a = n ∧ 4 ∣ tot a - 2*height c

theorem coord_bound (hp : Small p) (ha : energy a ≤ cutoff p) (i : Ax) :
    -radius p ≤ a i ∧ a i ≤ radius p := by
  have hq : a i ^ 2 ≤ normNum a := by
    rw [normNum_eq]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hx : a i ^ 2 ≤ (cutoff p:ℤ) := hq.trans (by rw [← energy_int]; exact_mod_cast ha)
  rcases hp with rfl|rfl <;> norm_num [cutoff,radius] at hx ⊢ <;>
    constructor <;> by_contra! <;> nlinarith

theorem box_mem {c : Word} : a ∈ box p k r c ↔
    (∀ i, -radius p ≤ a i ∧ a i ≤ radius p) ∧ CoordOK p k r c a := by
  simp only [box,Fintype.mem_piFinset,coordinateBox,Finset.mem_filter,Finset.mem_Icc,CoordOK,
    forall_and]

theorem allowed_mem (hp : Small p) (hn : n ≤ cutoff p) {c : code N} :
    a ∈ allowed p k r c n ↔ Legal p k r c a ∧ energy a = n := by
  simp only [allowed,Finset.mem_filter,box_mem,Legal]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.2⟩,h.2.1⟩,
    fun h => ⟨⟨coord_bound hp (h.2.le.trans hn),h.1.1⟩,h.2,h.1.2⟩⟩

def layer (g : Space) (p k : ℤ) (c : code N) (n : ℕ) :=
  {x : Space | fiber g k c x ∧ level p x = (n:ℝ)}

def ExactGrid.layerEquiv (hN : ExactGrid N) (hp : Small p) (hg : g ∈ N)
    (hr : p • g = iv r) (he : 2 ∣ tot r) (k : ℤ) (c : code N) (hn : n ≤ cutoff p) :
    ↥(allowed p k r c n) ≃ ↥(layer g p k c n) := by
  let f : ↥(allowed p k r c n) → ↥(layer g p k c n) := fun a =>
    ⟨divide p a.val,
      (hN.criterion hp.odd hg hr he k c a.val).mpr ((allowed_mem hp hn).mp a.property).1,
      by rw [energy_eq hp.odd,((allowed_mem hp hn).mp a.property).2]⟩
  refine Equiv.ofBijective f ⟨fun _ _ h =>
    Subtype.ext (divide_inj hp.odd (congrArg Subtype.val h)),?_⟩
  intro x
  obtain ⟨a,ha,hx⟩ := hN.onto_lifts hp.odd hg hr he k c x.property.1
  have hv := x.property.2
  rw [← hx,energy_eq hp.odd,Nat.cast_inj] at hv
  exact ⟨⟨a,(allowed_mem hp hn).mpr ⟨ha,hv⟩⟩,Subtype.ext hx⟩

end
end Leech24.Frame
