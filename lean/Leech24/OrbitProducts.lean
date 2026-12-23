import Leech24.DiagonalBilinear

/-!
# Changing the orthogonal frame in moment calculations
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Rigidity Finset
open Real (sqrt)
variable {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}
  {b u : OrthonormalBasis Ax ℝ Space} {d r w : Ax → ℝ}
  {x y z : Space} {i j l t : Ax}

def cross (H : Bil) (x y : Space) (g : Aut) := H (g.val x) (g.val y)
def valQ (H : Bil) (x : Space) (g : Aut) := H (g.val x) (g.val x)

theorem valQ_eq (b : OB) (d : Ax → ℝ) (x : Space) (g : Aut) :
    valQ (bil b d) x g = quad b d (g.val x) := bil_diag _ _ _

theorem av_product (L : I → Bil) (hs : ∀ i, Sym (L i)) (hn : Fintype.card I ≤ 4)
    (x y : I → Space) (e : Rot) :
    av (fun g => ∏ i, cross (L i) (e (x i)) (e (y i)) g) =
      av (fun g => ∏ i, cross (L i) (x i) (y i) g) := by
  let v (p : I × Bool) := if p.2 then y p.1 else x p.1
  have h := orbit_isotropic L hs hn e v
  rw [averaged_eq,averaged_eq] at h
  exact h

theorem av_power {H : Bil} (h : Sym H) (hn : n ≤ 4) (x y : Space) (e : Rot) :
    av (fun g => cross H (e x) (e y) g ^ n) = av (fun g => cross H x y g ^ n) := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    av_product (fun _ : Fin n => H) (fun _ => h) (by simpa)
      (fun _ => x) (fun _ => y) e

open Matrix
open scoped Matrix

theorem av_prod2 {H : Bil} (h : Sym H) (e : Rot) (x0 y0 x1 y1 : Space) :
    av (fun g => cross H (e x0) (e y0) g * cross H (e x1) (e y1) g) =
      av (fun g => cross H x0 y0 g * cross H x1 y1 g) := by
  simpa [Fin.prod_univ_succ,mul_assoc] using
    av_product (fun _ : Fin 2 => H) (fun _ => h) (by simp)
      ![x0,x1] ![y0,y1] e

theorem av_prod3 {H : Bil} (h : Sym H) (e : Rot) (x0 y0 x1 y1 x2 y2 : Space) :
    av (fun g => cross H (e x0) (e y0) g * cross H (e x1) (e y1) g * cross H (e x2) (e y2) g) =
      av (fun g => cross H x0 y0 g * cross H x1 y1 g * cross H x2 y2 g) := by
  simpa [Fin.prod_univ_succ,mul_assoc] using
    av_product (fun _ : Fin 3 => H) (fun _ => h) (by simp)
      ![x0,x1,x2] ![y0,y1,y2] e

theorem av_prod4 {H : Bil} (h : Sym H) (e : Rot) (x0 y0 x1 y1 x2 y2 x3 y3 : Space) :
    av (fun g => cross H (e x0) (e y0) g * cross H (e x1) (e y1) g * cross H (e x2) (e y2) g * cross H (e x3) (e y3) g) =
      av (fun g => cross H x0 y0 g * cross H x1 y1 g * cross H x2 y2 g * cross H x3 y3 g) := by
  simpa [Fin.prod_univ_succ,mul_assoc] using
    av_product (fun _ : Fin 4 => H) (fun _ => h) (by simp)
      ![x0,x1,x2,x3] ![y0,y1,y2,y3] e

end
end Leech24.Symmetry
