import Leech24.ToneBounds

/-!
# Equation (28) and common bounds for the finite set of frequencies
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

open Frame Laguerre Extraction
open Real (pi exp)
namespace Spectrum
variable {G : List Tone}

def Valid (G : List Tone) : Prop := ∀ u ∈ G, Tone.Valid u

def offset (G : List Tone) := (G.map Tone.offset).sum
def tail (G : List Tone) := (G.map Tone.tail).sum

theorem valid_of_all (h : G.all Tone.good = true) : Valid G := by
  rw [List.all_eq_true] at h
  exact fun u hu => Tone.verified (h _ hu)

theorem Valid.head {u : Tone} (h : Valid (u::G)) : u.Valid := h u (by simp)

theorem Valid.rest {u : Tone} (h : Valid (u::G)) : Valid G :=
  fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem Valid.offset_le (h : Valid G) : (offset G:ℝ) ≤ gstar G 0 := by
  induction G with
  | nil => simp [offset,gstar]
  | cons u G ih =>
    simpa only [offset,gstar,List.map_cons,List.sum_cons,Rat.cast_add] using
      add_le_add h.head.offset (ih h.rest)

theorem Valid.tail_nonneg (h : Valid G) : 0 ≤ (tail G:ℝ) := by
  induction G with
  | nil => simp [tail]
  | cons u G ih =>
    simpa only [tail,List.map_cons,List.sum_cons,Rat.cast_add] using
      add_nonneg h.head.tail_pos (ih h.rest)

theorem Valid.tail_le (h : Valid G) (hx : 48 ≤ x) :
    |gstar G x| ≤ (tail G:ℝ) * exp (-(1/4)*x) := by
  induction G with
  | nil => simp [gstar,tail]
  | cons u G ih =>
    have hh := (abs_add_le _ _).trans (add_le_add (h.head.tail_le hx) (ih h.rest))
    simpa only [gstar,tail,List.map_cons,List.sum_cons,Rat.cast_add,add_mul] using hh

def value (G : List Tone) (L : Submodule ℤ Space) :=
  (G.map (fun u => u.summed L)).sum

def bound (G : List Tone) (L : Submodule ℤ Space) :=
  (G.map (fun u => u.w*amplitude L u.a u.f)).sum


theorem Valid.hasSum (h : Valid G) (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L] :
    HasSum (fun v : L => gstar G (q v.val)) (value G L) := by
  induction G with
  | nil => simp only [value,gstar,List.map_nil,List.sum_nil]; exact hasSum_zero
  | cons u G ih =>
    simpa only [gstar,value,List.map_cons,List.sum_cons] using
      (Tone.hasSum h.head.freq L).add (ih h.rest)

theorem Valid.upper (h : Valid G) (L : Submodule ℤ Space) :
    value G L ≤ bound G L := by
  induction G with
  | nil => simp [value,bound]
  | cons u G ih =>
    have ha : 0 ≤ u.amp := by exact_mod_cast h.head.amplitude.le
    simpa only [value,bound,List.map_cons,List.sum_cons] using
      add_le_add (u.summed_le L ha) (ih h.rest)

end Spectrum
end
end Leech24.Radial
