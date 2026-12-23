import Leech24.PriceRows

/-!
# Splitting a kernel reduction across first-block weights

Each proof term covers a smaller interval. The general composition
lemmas below ensure that no endpoint is omitted.
-/
namespace Leech24.Frame
noncomputable section

theorem up_more {f : ℕ → Bool} {n : ℕ} (ha : f (n+1)) (hb : upTo f n) :
    upTo f (n+1) := by
  rw [upTo,Bool.and_eq_true]
  exact ⟨ha,hb⟩

theorem Excluded.verify {S : Scheme} {B : ℕ} (rs : Rates) (r h : ℕ)
    (hs : validRates S.p rs && decide
      (ceilingCost S.p rs < tariff S origin rs + ((B:ℤ)-1)*(r:ℤ)))
    (hc : let b := S.lengths;
        upTo (fun i => upTo (fun j => upTo (fun k =>
          let x := (i,j,k)
          if 8 ≤ size3 x ∧ 2 ∣ size3 x then
            checkKind S rs r h (x,0) && checkKind S rs r h (x,1)
          else true) b.2.2) b.2.1) b.1) :
    Excluded S B := by
  apply Excluded.byRows rs r h
  rw [certify,Bool.and_eq_true]
  exact ⟨hs,hc⟩

end
end Leech24.Frame
