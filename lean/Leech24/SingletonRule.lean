import Leech24.OrbitProducts

/-!
# A singleton index in an exchangeable array with zero marginal sums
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

variable {g : Aut} {H : Bil} {A B C D : ℝ}

theorem singleton_rule (s : Finset Ax) (f : Ax → ℝ) (hz : ∑ i, f i = 0)
    (he : ∀ e : Equiv.Perm Ax, (∀ i ∈ s, e i = i) → ∀ i, f (e i) = f i)
    (hs : ∀ i ∈ s, f i = 0) (j : Ax) : f j = 0 := by
  by_cases hj : j ∈ s
  · exact hs j hj
  have hx (i) (hi : i ∈ sᶜ) : f i = f j := by
    have hh (k) (hk : k ∈ s) : Equiv.swap j i k = k :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hj (h ▸ hk))
        (fun h => mem_compl.mp hi (h ▸ hk))
    simpa only [Equiv.swap_apply_left] using he _ hh j
  rw [← sum_add_sum_compl s,sum_eq_zero hs,zero_add,
    sum_congr rfl hx,sum_const,nsmul_eq_mul] at hz
  have hp : 0 < sᶜ.card := Finset.card_pos.mpr ⟨j,mem_compl.mpr hj⟩
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem degree2_zero (f : Ax → Ax → ℝ)
    (h : ∀ (e : Equiv.Perm Ax) i j, f (e i) (e j) = f i j)
    (hz : ∀ i, ∑ j, f i j = 0) (hd : ∀ i, f i i = 0) (i j : Ax) : f i j = 0 := by
  apply singleton_rule {i} (f i) (hz i) _ _ j
  · intro e he j; simpa only [he i (mem_singleton_self i)] using h e i j
  simpa using hd i

theorem degree3_zero (f : Ax → Ax → Ax → ℝ)
    (h : ∀ (e : Equiv.Perm Ax) i j l, f (e i) (e j) (e l) = f i j l)
    (ha : ∀ i j l, f i j l = f j i l) (hb : ∀ i j l, f i j l = f i l j)
    (hz : ∀ i j, ∑ l, f i j l = 0) (hd : ∀ i, f i i i = 0) (i j l : Ax) : f i j l = 0 := by
  have hi (i j : Ax) : f i i j = 0 :=
    degree2_zero (fun i j => f i i j) (fun e i j => h e i i j) (fun i => hz i i) hd i j
  apply singleton_rule {i,j} (f i j) (hz i j) _ _ l
  · intro e he l; simpa only [he i (by simp),he j (by simp)] using h e i j l
  intro a hmem
  simp only [mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|rfl
  · rw [hb,hi]
  rw [ha,hb,hi]

end
end Leech24.Symmetry
