import Leech24.PackedJet

/-!
# The real part of a finite Gaussian mixture
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

variable {G : List Tone} {p : Plan} {A : PairData} {w : ℕ} {c : ℚ}

def gstar (G : List Tone) (x : ℝ) := (G.map (fun u => u.actual x)).sum

def mixPoly (B : Band) : List Tone → Packed
  | [] => ⟨[],1⟩
  | u::us => (u.poly B).add (mixPoly B us)

def mixCheck (B : Band) (G : List Tone) := G.all (fun u => u.ok B)

theorem mixPoly_pos (B : Band) (G : List Tone) : 0 < (mixPoly B G).d := by
  induction G with
  | nil => exact Nat.one_pos
  | cons u us ih => exact Nat.lcm_pos (pack_pos _ _ _) ih

theorem mix_lower (hc : mixCheck B G = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (mixPoly B G).value t ≤ Real.exp (p₀*B.x t)*gstar G (B.x t) := by
  induction G with
  | nil => simp [mixPoly,Packed.value,Code.series,gstar]
  | cons u us ih =>
    rw [mixCheck,List.all_cons,Bool.and_eq_true] at hc
    have he : gstar (u::us) (B.x t) = u.actual (B.x t)+gstar us (B.x t) := by simp [gstar]
    rw [mixPoly,Packed.add_ok (f := u.poly B) (pack_pos _ _ _) (mixPoly_pos _ _),Tone.poly_val,he,mul_add]
    exact add_le_add (Tone.lower_ok hc.1 ht) (ih hc.2)

theorem Packed.cont (u : Packed) : Continuous u.value :=
  (Jet.series_continuous _).div_const _

end
end Leech24.Radial
