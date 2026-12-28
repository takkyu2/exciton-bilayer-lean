module

public import Exciton.Response
public import Exciton.Plane

/-! Rectangular tori with a specified finite box as the repeat unit. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

variable {ι : Type} [DecidableEq ι]

abbrev Point (S : ι → ℕ) := ∀ i, ZMod (S i)
abbrev Edge (S : ι → ℕ) := Point S × ι
def unit (S : ι → ℕ) (i : ι) : Point S := Pi.single i 1
def tip {S : ι → ℕ} (e : Edge S) : Point S := e.1 + unit S e.2
def grid {S : ι → ℕ} (w : Edge S → ℝ) : Net (Point S) (Edge S) := ⟨tip,Prod.fst,w⟩

variable {S : ι → ℕ}
@[simp] theorem tip_dir (x : Point S) (i : ι) : tip (x,i) i = x i + 1 := by simp [tip,unit]
theorem tip_ne (x : Point S) {i j : ι} (h : j ≠ i) : tip (x,i) j = x j := by
  simp [tip,unit,Pi.single_eq_of_ne h]

theorem proper (h : ∀ i, 3 ≤ S i) (w : Edge S → ℝ) : Proper (grid w) := by
  rintro ⟨x,i⟩ he
  have hh : tip (x,i) i = x i := congrFun he i
  rw [tip_dir] at hh
  have hh' := ZMod.one_eq_zero_iff.mp (add_left_cancel (hh.trans (add_zero _).symm))
  have := h i
  omega

theorem tip_inj (i : ι) : Function.Injective fun x : Point S => tip (x,i) :=
  fun _ _ h => add_right_cancel (b := unit S i) h

abbrev Box (P N : ι → ℕ) := Point (fun i => P i * N i)
abbrev Bond (P N : ι → ℕ) := Edge (fun i => P i * N i)

variable {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

def cell (P N : ι → ℕ) (x : Box P N) : Point N := fun i => ↑((x i).val / P i)
def within (P N : ι → ℕ) (x : Box P N) : Point P := fun i => ↑(x i).val
def boundary (P N : ι → ℕ) (e : Bond P N) := P e.2 ∣ (e.1 e.2).val + 1

omit [DecidableEq ι] in
theorem cell_val (x : Box P N) (i : ι) : (cell P N x i).val = (x i).val / P i := by
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul (NeZero.pos _),Nat.mul_comm (N i)]
  exact (x i).val_lt

omit [DecidableEq ι] [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] in
theorem within_val (x : Box P N) (i : ι) : (within P N x i).val = (x i).val % P i :=
  ZMod.val_natCast ..

omit [DecidableEq ι] in
theorem cell_ext {x y : Box P N} (h : cell P N x = cell P N y)
    (k : within P N x = within P N y) : x = y := by
  funext i
  apply ZMod.val_injective
  have h₁ := congrArg ZMod.val (congrFun h i)
  have h₂ := congrArg ZMod.val (congrFun k i)
  simp only [cell_val,within_val] at h₁ h₂
  rw [← Nat.mod_add_div (x i).val (P i),h₁,h₂,Nat.mod_add_div]

theorem cell_succ (x : Box P N) (i : ι) :
    cell P N (tip (x,i)) i =
    cell P N x i + if P i ∣ (x i).val + 1 then 1 else 0 := by
  have he : (↑(((x i).val + 1) / P i) : ZMod (N i)) =
      cell P N x i + if P i ∣ (x i).val + 1 then 1 else 0 := by
    rw [Nat.succ_div,Nat.cast_add,cell]
    split <;> simp
  rw [← he,cell,tip_dir,Plane.plus_one_val]
  split
  · next h => rw [h,Nat.mul_div_cancel_left _ (NeZero.pos _),Nat.zero_div,
      Nat.cast_zero,ZMod.natCast_self]
  · rfl

omit [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] in
theorem cell_ne (x : Box P N) {i j : ι} (h : j ≠ i) :
    cell P N (tip (x,i)) j = cell P N x j := by rw [cell,tip_ne x h,cell]

theorem cell_tip (x : Box P N) (i : ι) :
    cell P N (tip (x,i)) = if P i ∣ (x i).val + 1 then tip (cell P N x,i) else cell P N x := by
  funext j
  by_cases h : j = i
  · subst j
    rw [cell_succ]
    split <;> simp
  rw [cell_ne x h]
  split <;> simp [tip_ne _ h]

omit [DecidableEq ι] in
theorem wrap (x : Box P N) (i : ι) (h : (x i).val + 1 = P i * N i) :
    boundary P N (x,i) ∧ (cell P N x i).val + 1 = N i := by
  have hd : P i ∣ (x i).val + 1 := h.symm ▸ dvd_mul_right _ _
  refine ⟨hd,?_⟩
  have he := Nat.succ_div (a := (x i).val) (b := P i)
  rw [ite_eq_left hd,h,Nat.mul_div_cancel_left _ (NeZero.pos _)] at he
  rw [cell_val,he]

omit [DecidableEq ι] in
theorem wrap_iff (x : Box P N) (i : ι) (h : P i ∣ (x i).val + 1) :
    (x i).val + 1 = P i * N i ↔ (cell P N x i).val + 1 = N i := by
  refine ⟨fun k => (wrap _ _ k).2,?_⟩
  intro hv
  rw [cell_val] at hv
  nth_rw 1 [← Nat.mul_div_cancel' h]
  rw [Nat.succ_div,ite_eq_left h,hv]

variable [Fintype ι]

theorem card_point (S : ι → ℕ) [∀ i, NeZero (S i)] :
    Fintype.card (Point S) = ∏ i, S i := by simp [Point,Fintype.card_pi,ZMod.card]

theorem card_box (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] :
    Fintype.card (Box P N) = (∏ i, P i) * ∏ i, N i := by
  rw [card_point,prod_mul_distrib]

theorem card_bond (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] :
    Fintype.card (Bond P N) = (∏ i, P i) * (∏ i, N i) * Fintype.card ι := by
  rw [Fintype.card_prod,card_box]

end Torus
end Exciton
