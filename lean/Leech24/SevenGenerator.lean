import Leech24.OrientBlocks

/-!
# The two-torsion and any element of order seven exhaust the quotient
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {G : Type*} [AddCommGroup G] {N : Submodule ℤ Space}
  {g : Space} {r : ZVec} {i : Ax}

def sevenMap (x : G) (a : Fin 7 × twoPart G) :=
  (a.1.val:ℤ) • x + a.2.val

theorem sevenMap_double (x : G) (a : Fin 7 × twoPart G) :
    sevenMap x a + sevenMap x a = (2*(a.1.val:ℤ)) • x := by
  rw [sevenMap,add_add_add_comm,show a.2.val+a.2.val=0 from a.2.property,add_zero,
    mul_smul,two_smul]

theorem sevenMap_inj (P : Projection grid N G) (x : N) (ho : OrderGrid x.val 7) :
    Function.Injective (sevenMap (P.π x)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have ht : (2*(i.val:ℤ)) • P.π x = (2*(j.val:ℤ)) • P.π x :=
    (sevenMap_double (P.π x) (i,a)).symm.trans (by rw [he,sevenMap_double])
  have hz : (2*(i.val:ℤ)-2*(j.val:ℤ)) • x.val ∈ grid := by
    rw [← Submodule.coe_smul,← P.kernel,map_zsmul,sub_smul,ht,sub_self]
  have hm := (ho _).mp hz
  have hij : i=j := Fin.ext (by omega)
  subst j
  rw [sevenMap,sevenMap] at he
  have hab : a=b := Subtype.ext (add_left_cancel he)
  rw [hab]

variable [Finite G]

theorem seven_decompose (hN : ExactGrid N) (P : Projection grid N G)
    (hn : Nat.card G = 7168) (hc : Nat.card (code N) = 1024)
    (hg : g ∈ N) (ho : OrderGrid g 7) (y : N) :
    ∃ a : ℤ, y.val+y.val - a • g ∈ grid := by
  let x : N := ⟨g,hg⟩
  have hb : Function.Bijective (sevenMap (P.π x)) := by
    rw [Nat.bijective_iff_injective_and_card,Nat.card_prod,Nat.card_fin,
      ← hN.code_card P,hc,hn]
    exact ⟨sevenMap_inj P x ho,by decide⟩
  obtain ⟨a,ha⟩ := hb.2 (P.π y)
  refine ⟨2*(a.1.val:ℤ),?_⟩
  change ((y+y-(2*(a.1.val:ℤ)) • x:N):Space) ∈ grid
  rw [← P.kernel,map_sub,map_add,map_zsmul,← ha,sevenMap_double,sub_self]

theorem dual_of_zero (hN : ExactGrid N) (P : Projection grid N G)
    (hn : Nat.card G = 7168) (hc : Nat.card (code N) = 1024)
    (hg : g ∈ N) (ho : OrderGrid g 7) (hr : (7:ℤ) • g = iv r) (hi : 7 ∣ r i) :
    Dual N ((2:ℝ) • basisVec i) := by
  obtain ⟨z,hz⟩ := hi
  have hgi : g i = z := by
    have hh := congrArg (fun x : Space => x i) hr
    simp only [PiLp.smul_apply,iv_at,hz,← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul] at hh
    push_cast at hh
    linarith
  intro y hy
  obtain ⟨a,ha⟩ := seven_decompose hN P hn hc hg ho (⟨y,hy⟩ : N)
  obtain ⟨b,hb,_⟩ := grid_iff.mp ha
  change y+y-a • g = iv b at hb
  have hv := congrArg (fun x : Space => x i) hb
  simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,hgi,iv_at,
    ← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul] at hv
  refine ⟨b i + a*z,?_⟩
  rw [real_inner_smul_left,coord_left]
  push_cast
  linarith

end
end Leech24.Frame
