import Leech24.BottomSpectrum
import Leech24.SectionBounds
import Leech24.HoleData7

/-!
# The eight rational cycle charges and their geometric meaning
-/
namespace Leech24.SpectrumGrid
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Rigidity Cycles Symmetry Finset
variable {T : Space ≃L[ℝ] Space} {S : Strain T}
variable {d : Ax → ℝ} {h ε A K V U B C J : ℝ}

structure Row where
  n : ℕ
  L : ℚ
  m : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ

inductive Choice where
  | p7_3 | p7_3p8 | p7_4p9 | p7_6p1 | p9_5 | p9_6p75 | p9_10 | p9_18

def price : Choice → Row
  | .p7_3 => ⟨7,3,10,259/2500,3845249/2300000,7733164625511/8677900000000,
      -117627599/90160000,1207687333/177100000000⟩
  | .p7_3p8 => ⟨7,19/5,10,193/1000,2362661/1150000,912351794679/1084737500000,
      -3318835829/2479400000,257652099/44275000000⟩
  | .p7_4p9 => ⟨7,49/10,10,9059/25000,1269351/503125,1435297779981/1735580000000,
      -6863129487/4958800000,177588993/35420000000⟩
  | .p7_6p1 => ⟨7,61/10,10,2609/12500,11579107/4025000,3714511827/4427500000,
      -3383310443/2479400000,1803281/385000000⟩
  | .p9_5 => ⟨9,5,24,6423/50000,156414081/77740000,994048375333249/1750899150000000,
      -19345135761/19333600000,1019653829761243/273140267400000000⟩
  | .p9_6p75 => ⟨9,27/4,24,16953/100000,52425669/23920000,123402434829329/187596337500000,
      -295101469783/266803680000,3264346416352859/819420802200000000⟩
  | .p9_10 => ⟨9,10,15,26841/100000,351422661/119600000,1300731832838993/2626348725000000,
      -93698976353/111168200000,1562979268599277/819420802200000000⟩
  | .p9_18 => ⟨9,18,24,18069/25000,7215719379/1554800000,589027620566357/1500770700000000,
      -982358686519/1334018400000,6040961966603/6401725017187500⟩

theorem price_pos (t : Choice) : 0 < (price t).n := by cases t <;> decide

def Row.real (P : Row) : Charge := ⟨P.a,P.b,P.c,P.d,P.e⟩

def Row.reached (P : Row) (S : Strain T) (h ε : ℝ) :=
  marginTarget P.n S.J h P.L P.m ε ≤ P.real.value S.δ

theorem mean_ge {r n : ℕ} [NeZero n] [NeZero r] {X : Atlas n} {F : Form}
    {Y : Sample → Triplet} {m : ℝ} {D : Hole Standard.Λ (Fin r) (Fin n)}
    (hb : Bottom S.δ h) (hc : MarginCover S ε) (he : 0 ≤ ε) (hu : ε ≤ 1/20)
    (hr : RayLimit r X) (hg : IsGram D.y) (hy : Checks n Y)
    (hf : Checked X F) (hm : Slack n F m) :
    marginTarget n S.J h F.level m ε ≤ theory r n Y F S.δ := by
  by_contra! hl
  have hh : theory r n Y F S.δ < av (fun g => totalCharge F S (transport D g)) := by
    apply lt_av
    intro g
    apply lt_of_lt_of_le hl
    exact le_of_not_gt fun ht => hf.eq_F2 hr hm (transport_gram (A := D) hg g) he hu
      hb.nonneg hb.form ht hc
  rw [hy.charge S D hg] at hh
  exact lt_irrefl _ hh

end
end Leech24.SpectrumGrid
