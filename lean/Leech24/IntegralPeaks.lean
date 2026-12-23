import Leech24.AutGroup
import Leech24.AbelProfile

/-!
# A finite test on the four largest numerator magnitudes
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Frame.Shell Finset
open Matrix
open scoped Matrix
open Real (sqrt)
variable {i j l m : Ax} {x y : Space} {p : Fin 4 → Ax} {z : ZVec}
  {g : Aut} {s : ℝ}


def Profile (x : Space) (f : Ax → ℕ) :=
  (∀ i, |x i| = (f i:ℝ)) ∧ (∀ i j, f i%2 = f j%2) ∧ ∑ i, (f i)^2 = 64

theorem scaled_profile (hx : x ∈ Standard.Λ) (he : q x = 8) :
    ∃ f, Profile ((sqrt 8) • x) f := by
  change x ∈ (Standard.Λ : Set Space) at hx
  rw [standard_set] at hx
  obtain ⟨c,b,z,_,_,_,rfl⟩ := hx
  let w := leechNum b c z
  let f := fun i => (w i).natAbs
  have hs : sqrt 8 • leechPoint b c z = iv w := smul_inv_smul₀ (by positivity) _
  have ht (i) : |(iv w) i| = (f i:ℝ) := by simp [iv_at,f]
  rw [hs]
  refine ⟨f,ht,?_,?_⟩
  · intro i j
    unfold f w
    rw [leechNum_at,leechNum_at]
    omega
  have hq : q (iv w) = 64 := by
    rw [← hs,q_smul,Real.sq_sqrt (by norm_num),he]
    norm_num
  have hv : ∑ i, (f i:ℝ)^2 = 64 := by
    simp only [← ht,sq_abs,← q_coord,hq]
  exact_mod_cast hv

theorem Profile.bound {f : Ax → ℕ} (h : Profile x f) (i : Ax) : f i < 9 := by
  have he := single_le_sum (f := fun j => f j ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [h.2.2] at he
  change f i ^ 2 ≤ 64 at he
  by_contra! hn
  have ht := Nat.pow_le_pow_left hn 2
  omega

theorem Profile.sorted {f : Ax → ℕ} (_h : Profile x f) :
    ∃ e : Equiv.Perm Ax, Antitone (f ∘ e) := by
  let e := Tuple.sort (fun i => -(f i:ℤ))
  refine ⟨e,fun i j hij => ?_⟩
  exact_mod_cast neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(f i:ℤ)) hij)

set_option maxHeartbeats 2500000 in
theorem top_test : ∀ a b c d : Fin 9,
    d.val ≤ c.val → c.val ≤ b.val → b.val ≤ a.val →
    b.val%2 = a.val%2 → c.val%2 = a.val%2 → d.val%2 = a.val%2 →
    b.val+c.val+d.val ≤ a.val →
    a.val^2+b.val^2 ≤ 64 →
    a.val^2 + 23*(a.val%2) ≤ 64 →
    64 ≤ a.val^2+b.val^2+c.val^2+21*d.val^2 →
    a.val = 8 ∨ (a.val = 6 ∧ b.val = 2 ∧ c.val = 2 ∧ d.val = 2) := by
  decide +kernel

end
end Leech24.Symmetry
