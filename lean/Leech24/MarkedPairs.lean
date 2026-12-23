import Leech24.PairStar

/-!
# Lifting the seven pairs through one chosen position
-/
namespace Leech24.Frame
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



variable {C D : BCode} {O T : Finset Ax} {i j : Ax}

structure MatchedPairs (m : OutsideMatch C D O T) where
  a : Ax
  b : Ax
  src : a ∈ O
  dst : b ∈ T
  f : Ax → Ax
  bij : Set.BijOn f (↑(O.erase a)) (↑(T.erase b))
  pairs : ∀ i ∈ O.erase a, ∃ x ∈ C, ∃ y ∈ D,
    supp y ∩ Tᶜ = m.right x ∧ supp x ∩ O = {a,i} ∧ supp y ∩ T = {b,f i}

theorem match_pairs (h : Marked C O) (g : Marked D T) (m : OutsideMatch C D O T) :
    Nonempty (MatchedPairs m) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < O.card by rw [h.eight]; decide)
  have hu (i : Ax) (hi : i ∈ O.erase a) :
      ∃ x ∈ C, ∃ y ∈ D, supp y ∩ Tᶜ = m.right x ∧ supp x ∩ O = {a,i} ∧ width y T = 2 := by
    obtain ⟨hn,hh⟩ := Finset.mem_erase.mp hi
    have ht : ({a,i}:Finset Ax) ⊆ O := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hh)
    have hw := Finset.card_pair (Ne.symm hn)
    obtain ⟨x,hx,h₁⟩ := h.project ht (by rw [hw])
    obtain ⟨y,hy,h₂,h₃⟩ := m.transport_pair h g hx ((congrArg Finset.card h₁).trans hw)
    exact ⟨x,hx,y,hy,h₂,h₁,h₃⟩
  choose! x hx y hy hr hl hw using hu
  let P := fun i => supp (y i) ∩ T
  have hn : (O.erase a).card = 7 := by rw [Finset.card_erase_of_mem ha,h.eight]
  have ht : Clique (O.erase a) P T := by
    refine ⟨by rw [hn]; decide,hw,fun _ _ => Finset.inter_subset_right,?_⟩
    intro i hi j hj he
    have hh := m.interParity h g (hx _ hi) (hx _ hj) (hy _ hi) (hy _ hj) (hr _ hi) (hr _ hj)
    rw [hl _ hi,hl _ hj,pair_overlap he] at hh
    exact odd_overlap (hw _ hi) hh.symm
  obtain ⟨b,hb,f,hf,hp⟩ := ht.realize (by rw [hn,g.eight])
  exact ⟨⟨a,b,ha,hb,f,hf,fun i hi =>
    ⟨x i,hx _ hi,y i,hy _ hi,hr _ hi,hl _ hi,hp i hi⟩⟩⟩

namespace MatchedPairs

variable {m : OutsideMatch C D O T} (p : MatchedPairs m)

def onAxes (i : Ax) := if i=p.a then p.b else if i ∈ O then p.f i else m.f i

theorem at_base : p.onAxes p.a = p.b := if_pos rfl
theorem at_inner (hi : i ∈ O.erase p.a) : p.onAxes i = p.f i := by
  obtain ⟨hn,hh⟩ := Finset.mem_erase.mp hi
  rw [onAxes,if_neg hn,if_pos hh]
theorem at_outer (hi : i ∈ Oᶜ) : p.onAxes i = m.f i := by
  have hn := Finset.mem_compl.mp hi
  rw [onAxes,if_neg (show i ≠ p.a from fun he => hn (he.symm ▸ p.src)),if_neg hn]

theorem inner_iff : p.onAxes i ∈ T ↔ i ∈ O := by
  by_cases h : i=p.a
  · subst i; simp [p.at_base,p.src,p.dst]
  by_cases hh : i ∈ O
  · have hi := Finset.mem_erase.mpr ⟨h,hh⟩
    rw [p.at_inner hi]
    exact iff_of_true (Finset.mem_erase.mp (p.bij.mapsTo hi)).2 hh
  have hi := Finset.mem_compl.mpr hh
  rw [p.at_outer hi]
  exact iff_of_false (Finset.mem_compl.mp (m.bij.mapsTo hi)) hh

theorem base_iff : p.onAxes i = p.b ↔ i = p.a := by
  refine ⟨fun he => ?_,fun h => by rw [h,p.at_base]⟩
  have hh : i ∈ O := p.inner_iff.mp (he.symm ▸ p.dst)
  by_contra hn
  have hi := Finset.mem_erase.mpr ⟨hn,hh⟩
  rw [p.at_inner hi] at he
  exact (Finset.mem_erase.mp (p.bij.mapsTo hi)).1 he

theorem inj : Function.Injective p.onAxes := by
  intro i j he
  have hi : i ∈ O ↔ j ∈ O := by rw [← p.inner_iff,he,p.inner_iff]
  have hn : i=p.a ↔ j=p.a := by rw [← p.base_iff,he,p.base_iff]
  by_cases h : i=p.a
  · exact h.trans (hn.mp h).symm
  by_cases ht : i ∈ O
  · have hx := Finset.mem_erase.mpr ⟨h,ht⟩
    have hy := Finset.mem_erase.mpr ⟨mt hn.mpr h,hi.mp ht⟩
    rw [p.at_inner hx,p.at_inner hy] at he
    exact p.bij.injOn hx hy he
  have hx := Finset.mem_compl.mpr ht
  have hy := Finset.mem_compl.mpr (mt hi.mpr ht)
  rw [p.at_outer hx,p.at_outer hy] at he
  exact m.bij.injOn hx hy he

def perm : Equiv.Perm Ax := Equiv.ofBijective p.onAxes ⟨p.inj,Finite.surjective_of_injective p.inj⟩

end MatchedPairs

end
end Leech24.Frame
