import Leech24.ConeMatrix

/-!
# Averages over 25 vertices and 600 oriented edges

The off-diagonal restriction is included in the definition of every
edge average. A function on ordered pairs need not be symmetric.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


abbrev Node := Fin 25
abbrev Nodes := Node → ℝ
abbrev Edges := Node → Node → ℝ

def others (i : Node) := Finset.univ.erase i

@[simp] theorem mem_others {i j : Node} : j ∈ others i ↔ j ≠ i := by simp [others]
@[simp] theorem card_others (i : Node) : (others i).card = 24 := by
  simp [others,Node]

def av (f : Nodes) := (∑ i, f i) / 25
def row (f : Edges) (i : Node) := ∑ j ∈ others i, f i j
def ea (f : Edges) := av (row f) / 24

theorem av_congr {f g : Nodes} (h : ∀ i, f i = g i) : av f = av g := congrArg av (funext h)
theorem av_mono {f g : Nodes} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by norm_num)

theorem av_nonneg {f : Nodes} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (by norm_num)

theorem av_const (r : ℝ) : av (fun _ => r) = r := by
  simp only [av,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem av_add (f g : Nodes) : av (fun i => f i + g i) = av f + av g := by
  rw [av,Finset.sum_add_distrib,add_div]
  rfl

theorem av_sub (f g : Nodes) : av (fun i => f i - g i) = av f - av g := by
  rw [av,Finset.sum_sub_distrib,sub_div]
  rfl

theorem av_mul (r : ℝ) (f : Nodes) : av (fun i => r * f i) = r * av f := by
  rw [av,← Finset.mul_sum,mul_div_assoc]
  rfl

theorem av_div (r : ℝ) (f : Nodes) : av (fun i => f i / r) = av f / r := by
  rw [av,← Finset.sum_div,div_right_comm]
  rfl

theorem row_off (f : Edges) (i : Node) : row f i = (∑ j, f i j) - f i i :=
  eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ _))

theorem row_full (f : Edges) (i : Node) : row f i = ∑ j, if j = i then 0 else f i j := by
  have he : others i = Finset.univ.filter (fun j => j ≠ i) := by ext; simp
  simp only [row,he,Finset.sum_filter,ne_eq,ite_not]

theorem row_add (f g : Edges) (i : Node) :
    row (fun i j => f i j + g i j) i = row f i + row g i := Finset.sum_add_distrib

theorem row_sub (f g : Edges) (i : Node) :
    row (fun i j => f i j - g i j) i = row f i - row g i := Finset.sum_sub_distrib _ _

theorem row_const (r : ℝ) (i : Node) : row (fun _ _ => r) i = 24 * r := by
  rw [row,Finset.sum_const,nsmul_eq_mul,card_others,Nat.cast_ofNat]

theorem ea_congr {f g : Edges} (h : ∀ i j, i ≠ j → f i j = g i j) : ea f = ea g := by
  unfold ea
  exact congrArg (· / 24) (av_congr fun i => Finset.sum_congr rfl fun j hj =>
    h i j (Ne.symm (mem_others.mp hj)))

theorem ea_mono {f g : Edges} (h : ∀ i j, i ≠ j → f i j ≤ g i j) : ea f ≤ ea g :=
  div_le_div_of_nonneg_right (av_mono (fun i => Finset.sum_le_sum fun j hj =>
    h i j (Ne.symm (mem_others.mp hj)))) (by norm_num)

theorem ea_nonneg {f : Edges} (h : ∀ i j, i ≠ j → 0 ≤ f i j) : 0 ≤ ea f :=
  div_nonneg (av_nonneg (fun i => Finset.sum_nonneg fun j hj =>
    h i j (Ne.symm (mem_others.mp hj)))) (by norm_num)

theorem ea_swap (f : Edges) : ea (fun i j => f j i) = ea f := by
  unfold ea av
  simp_rw [row_off,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]

theorem ea_left (f : Nodes) : ea (fun i _ => f i) = av f := by
  have hr : row (fun i _ => f i) = fun i => 24 * f i := by
    funext i
    rw [row,Finset.sum_const,card_others,nsmul_eq_mul,Nat.cast_ofNat]
  rw [ea,hr,av_mul]
  ring

theorem ea_right (f : Nodes) : ea (fun _ j => f j) = av f := by
  rw [ea_swap (fun i _ => f i),ea_left]

theorem ea_const (r : ℝ) : ea (fun _ _ => r) = r := (ea_left (fun _ => r)).trans (av_const r)

theorem ea_add (f g : Edges) : ea (fun i j => f i j + g i j) = ea f + ea g := by
  rw [ea,show row (fun i j => f i j + g i j) = _ from funext (row_add f g),av_add,add_div]
  rfl

theorem ea_sub (f g : Edges) : ea (fun i j => f i j - g i j) = ea f - ea g := by
  rw [ea,show row (fun i j => f i j - g i j) = _ from funext (row_sub f g),av_sub,sub_div]
  rfl

theorem ea_mul (r : ℝ) (f : Edges) : ea (fun i j => r * f i j) = r * ea f := by
  have hr : row (fun i j => r * f i j) = fun i => r * row f i :=
    funext fun _ => (Finset.mul_sum _ _ _).symm
  rw [ea,hr,av_mul,mul_div_assoc]
  rfl

theorem ea_div (r : ℝ) (f : Edges) : ea (fun i j => f i j / r) = ea f / r := by
  simp only [div_eq_mul_inv,mul_comm _ r⁻¹,ea_mul]

theorem ea_row (f : Edges) (g : Nodes) :
    ea (fun i j => g i * f i j) = av (fun i => g i * row f i) / 24 := by
  have hr : row (fun i j => g i * f i j) = fun i => g i * row f i :=
    funext fun _ => (Finset.mul_sum _ _ _).symm
  rw [ea,hr]

theorem ea_product (f g : Nodes) :
    ea (fun i j => f i * g j) = (25 * av f * av g - av (fun i => f i * g i))/24 := by
  have he : row (fun i j => f i * g j) =
      fun i => (∑ j, g j) * f i - f i * g i := by
    funext i
    rw [row_off,← Finset.mul_sum,mul_comm (f i)]
  rw [ea,he,av_sub,av_mul]
  unfold av
  ring

end
end Leech24.Angle
