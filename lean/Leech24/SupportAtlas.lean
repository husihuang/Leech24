import Leech24.RayTest
import Leech24.CycleTurns
import Leech24.PairColumns

/-!
# A finite table for all simultaneous supports
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

variable {p d w : Fin n → ℝ} {B : ℝ}

variable {z t : Fin n → ℤ} {V : Ray n} {v : Turn n} {m : ℕ}

def lapZ (z : Fin n → ℤ) (i : Fin n) := 2*z i - z (i-1) - z (i+1)
def codeRay (z : Fin n → ℤ) : Ray n := ⟨12,fun i => z i⟩

def Gate (z : Fin n → ℤ) := ∀ i, 0 ≤ z i ∧ 0 ≤ 12 + lapZ z i
instance (z : Fin n → ℤ) : Decidable (Gate z) := by unfold Gate; infer_instance

def goodRow (z : Fin n → ℤ) (v : Turn n) : ℕ :=
  block true (z ∘ turn v) (fun i => 12 + lapZ z (turn v i))
def badRow (t : Fin n → ℤ) (v : Turn n) : ℕ :=
  block false (fun i => -lapZ t (turn v i)) (t ∘ turn v)

def orbitBits (f : (Fin n → ℤ) → Turn n → ℕ) (z : Fin n → ℤ) :=
  joinBits ((turns n).map (f z))

def allBits (G H : List (Fin n → ℤ)) :=
  joinBits (G.map (orbitBits goodRow)) ||| joinBits (H.map (orbitBits badRow))

structure Atlas (n : ℕ) [NeZero n] where
  rays : List (Fin n → ℤ)
  cuts : List (Fin n → ℤ)
  valid : ∀ z ∈ rays, Gate z
  pos : ∀ t ∈ cuts, 0 < ∑ i, t i
  covers : allBits rays cuts = full (2*n)

theorem lapZ_cast (z : Fin n → ℤ) (i : Fin n) :
    (lapZ z i : ℝ) = lap (fun j => (z j:ℝ)) i := by
  simp [lap,lapZ]

theorem cast_turn (z : Fin n → ℤ) (v : Turn n) (i : Fin n) :
    (lapZ z (turn v i) : ℝ) = lap (fun j => (z (turn v j):ℝ)) i := by
  rw [lapZ_cast,← turn_lap]; rfl

theorem row_level (z : Fin n → ℤ) (v : Turn n) (i : Fin n) :
    ((12 + lapZ z (turn v i) : ℤ) : ℝ) = (codeRay (z ∘ turn v)).u i := by
  rw [Int.cast_add,cast_turn]
  norm_num [Ray.u,codeRay,Function.comp_def]

theorem Gate.feasible (h : Gate z) (v : Turn n) : (codeRay (z ∘ turn v)).Feasible := by
  constructor
  · exact fun i => Int.cast_nonneg.mpr (h (turn v i)).1
  intro i
  rw [← row_level]
  exact Int.cast_nonneg.mpr (h (turn v i)).2

omit [NeZero n] in
theorem read_orbit {S : List (Fin n → ℤ)} {f : (Fin n → ℤ) → Turn n → ℕ}
    (he : (joinBits (S.map (orbitBits f))).testBit m = true) :
    ∃ z ∈ S, ∃ v, (f z v).testBit m = true := by
  obtain ⟨x,hx,hh⟩ := join_ok _ _ he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,hy,hk⟩ := join_ok _ _ hh
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨z,hz,v,hk⟩

end
end Leech24.Cycles
