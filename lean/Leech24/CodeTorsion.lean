import Leech24.LiftParity

/-!
# The code is additively equivalent to the full two-torsion subgroup
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {G : Type*} [AddCommGroup G] {N : Submodule ℤ Space}
  (hN : ExactGrid N) (p : Projection grid N G)

def lifted (c : code N) : N := ⟨liftWord c,lift_mem c⟩

include hN in
theorem ExactGrid.proj_iff {x : N} {c : code N} :
    p.π x = p.π (lifted c) ↔ ∃ z, x.val = half c.val + iv z := by
  rw [p.same,hN.torus x.property (lifted c).property]
  change (∃ z, x.val - (half c.val + iv (offset c)) = iv z) ↔ _
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z+offset c,by rw [map_add,← hz]; abel⟩
  · rintro ⟨z,hz⟩
    exact ⟨z-offset c,by rw [map_sub,hz]; abel⟩

def ExactGrid.toTwo : code N →+ twoPart G where
  toFun c := ⟨p.π (lifted c),by
    change p.π (lifted c) + p.π (lifted c) = 0
    rw [← map_add,p.kernel]
    exact hN.coded_double c.property (offset c)⟩
  map_zero' := by
    apply Subtype.ext
    change p.π (lifted 0) = 0
    rw [p.kernel]
    have he := lift_mem (0 : code N)
    simp only [liftWord,Submodule.coe_zero,half_zero,zero_add] at he
    simpa only [lifted,liftWord,Submodule.coe_zero,half_zero,zero_add] using
      (iv_grid _).mpr ((hN _).mp he)
  map_add' c d := by
    apply Subtype.ext
    change p.π (lifted (c+d)) = p.π (lifted c) + p.π (lifted d)
    rw [← map_add,eq_comm,hN.proj_iff]
    refine ⟨offset c + offset d + carry c.val d.val,?_⟩
    change half c.val + iv (offset c) + (half d.val + iv (offset d)) =
      half (c.val + d.val) + _
    rw [add_add_add_comm,half_add,map_add,map_add]
    abel

theorem ExactGrid.toTwo_inj : Function.Injective (hN.toTwo p) := by
  intro c d h
  have he : p.π (lifted c) = p.π (lifted d) := congrArg Subtype.val h
  obtain ⟨z,hz,_⟩ := grid_iff.mp (p.same.mp he)
  exact Subtype.ext (half_rep_unique (z := offset c) (w := offset d) hz)

theorem ExactGrid.toTwo_surj : Function.Surjective (hN.toTwo p) := by
  intro x
  obtain ⟨r,hr,_⟩ := grid_iff.mp (p.lifts.dbl x)
  obtain ⟨z,hz⟩ := half_from_double hr
  have hh : red r ∈ code N := ⟨z,hz ▸ p.lifts_mem x⟩
  let c : code N := ⟨red r,hh⟩
  refine ⟨c,Subtype.ext ?_⟩
  change p.π (lifted c) = x.val
  exact ((hN.proj_iff p (x := p.sectionMap x.val) (c := c)).mpr ⟨z,hz⟩).symm.trans
    (p.project_section x.val)

def ExactGrid.codeEquiv : code N ≃+ twoPart G :=
  AddEquiv.ofBijective (hN.toTwo p) ⟨hN.toTwo_inj p,hN.toTwo_surj p⟩

include hN p in
theorem ExactGrid.code_card :
    Nat.card (code N) = Nat.card (twoPart G) :=
  Nat.card_congr (hN.codeEquiv p).toEquiv

theorem ExactGrid.psi_two (c : code N) :
    quotientPsi p (hN.toTwo p c).val = ↑(height c:ℝ) := by
  have he : p.π (p.sectionMap (p.π (lifted c))) = p.π (lifted c) := p.project_section _
  have hh := psi_grid (p.same.mp he)
  rw [map_sub] at hh
  exact (sub_eq_zero.mp hh).trans (hN.height_psi c)

end
end Leech24.Frame
