import Leech24.FitCertificate

/-!
# Rational evaluation of a list of fitted terms
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

open Auxiliary Frame Extraction
variable {p : Param} {u : Tone} {j : ℕ} {T H : ℚ} {pairs : List (Tone × Param)} {m : ℕ}

def price (T H : ℚ) (p : Param) := 24*p.b + p.c*T + p.d*H

def checkParam (j : ℕ) (T H : ℚ) (u : Tone) (p : Param) :=
  p.good u && decide (0 ≤ u.w) && decide ((j,p.seed) ∈ seedBook) &&
  readyAt j p.seed p.tau && (Input.real (price T H p)).small 512

structure Verified (j : ℕ) (T H : ℚ) (u : Tone) (p : Param) : Prop where
  fit : Fit u.a u.f p.tau p.b p.c p.d
  a : 0 < (u.a:ℝ)
  tau : 0 < (p.tau:ℝ)
  weight : 0 ≤ (u.w:ℝ)
  seed : (j,p.seed) ∈ seedBook
  ready : readyAt j p.seed p.tau = true
  size : (Input.real (price T H p)).small 512 = true

theorem verified {cuts : List ℚ} (hc : checkParam j T H u p = true)
    (hd : p.domain u w cuts = true) : Verified j T H u p := by
  simp only [checkParam,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hg,hw⟩,hm⟩,hr⟩,hs⟩ := hc
  refine ⟨Param.fit hg hd,?_,?_,by exact_mod_cast hw,hm,hr,hs⟩
  · simp only [Param.good,Bool.and_eq_true,decide_eq_true_eq] at hg
    exact_mod_cast (lt_trans (by norm_num : (0:ℚ) < 1) hg.1.1.1.1.1)
  · simp only [Param.good,Bool.and_eq_true,decide_eq_true_eq] at hg
    exact_mod_cast hg.1.1.2

def contribution (j : ℕ) (T H : ℚ) (u : Tone) (p : Param) :=
  u.w*(piBound/Band.rate)^12*transported j p.seed p.tau*(Input.real (price T H p)).upper

def total (j : ℕ) (T H : ℚ) (pairs : List (Tone × Param)) :=
  (pairs.map (fun z => contribution j T H z.1 z.2)).sum

def Checked (j : ℕ) (T H : ℚ) : List (Tone × Param) → Prop
  | [] => True
  | z::zs => Verified j T H z.1 z.2 ∧ Checked j T H zs

structure Group (j : ℕ) (T H : ℚ) (pairs : List (Tone × Param)) (m : ℕ) : Prop where
  all : Checked j T H pairs
  finalBound : total j T H pairs ≤ (m:ℚ)/100000

end
end Leech24.QuadraticFit
