import Leech24.AutGroup

/-!
# One explicit sextet and its signed block matrix
-/
namespace Leech24.Symmetry
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
open Real (sqrt)

open Matrix
open scoped Matrix

def tetrad : Ax → Fin 6 :=
  ![0,0,0,0,3,1,1,2,1,4,2,2,4,1,5,3,5,3,2,5,3,4,5,4]

def seat : Fin 6 → Fin 4 → Ax :=
  ![![0,1,2,3],
    ![5,6,8,13],
    ![7,10,11,18],
    ![4,15,17,20],
    ![9,12,21,23],
    ![14,16,19,22]]

def slot : Ax → Fin 4 :=
  ![0,1,2,3,0,0,1,0,2,0,1,2,1,3,0,1,1,2,3,2,3,2,3,3]

theorem seat_coord : ∀ b j, tetrad (seat b j) = b ∧ slot (seat b j) = j := by
  decide +kernel

theorem seat_back : ∀ i : Ax, seat (tetrad i) (slot i) = i := by decide +kernel

@[simp] theorem tetrad_seat (b : Fin 6) (j : Fin 4) : tetrad (seat b j) = b :=
  (seat_coord b j).1

@[simp] theorem slot_seat (b : Fin 6) (j : Fin 4) : slot (seat b j) = j :=
  (seat_coord b j).2

theorem seat_inj (b : Fin 6) : Function.Injective (seat b) :=
  Function.LeftInverse.injective (slot_seat b)

def seatEquiv : Fin 6 × Fin 4 ≃ Ax where
  toFun v := seat v.1 v.2
  invFun i := (tetrad i,slot i)
  left_inv _ := Prod.ext (tetrad_seat _ _) (slot_seat _ _)
  right_inv := seat_back

def coef (i j : Ax) : ℤ :=
  if tetrad i = tetrad j then
    if tetrad i = 0 then if i=j then -1 else 1
    else if i=j then 1 else -1
  else 0

theorem coef_symm (i j : Ax) : coef i j = coef j i := by
  unfold coef
  by_cases he : tetrad i = tetrad j
  · simp only [he,eq_comm (a:=i)]
  simp [he,Ne.symm he]

theorem coef_sign (i : Ax) (j : Fin 4) :
    coef (seat (tetrad i) j) i = 1 ∨ coef (seat (tetrad i) j) i = -1 := by
  simp only [coef,tetrad_seat,if_true]
  split_ifs <;> simp

theorem seat_sum {Y : Type*} [AddCommMonoid Y] (f : Ax → Y) :
    ∑ i, f i = ∑ b, ∑ j, f (seat b j) := by
  rw [← seatEquiv.sum_comp f,Fintype.sum_prod_type]
  rfl

theorem coef_dot (i j : Ax) :
    ∑ k, coef i k * coef k j = if i=j then 4 else 0 := by
  rw [seat_sum,sum_eq_single (tetrad i)]
  · exact (by decide +kernel : ∀ i j : Ax,
       ∑ s, coef i (seat (tetrad i) s) * coef (seat (tetrad i) s) j =
         if i=j then 4 else 0) i j
  · intro b _ hb
    apply sum_eq_zero
    intro s _
    simp [coef,Ne.symm hb]
  simp

end
end Leech24.Symmetry
