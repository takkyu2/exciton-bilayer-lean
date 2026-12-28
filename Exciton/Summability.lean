module

public import Exciton.Chart

/-! Uniform absolute row sums for the exponential cell bound. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus

theorem line_geometric (n : ℕ) [NeZero n] :
    ∑ z : ZMod n, (1/2:ℝ) ^ z.val ≤ 2 := by
  let e : ZMod n ≃ Fin n := Equiv.ofBijective (fun z => ⟨z.val,z.val_lt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => ZMod.val_injective n (congrArg Fin.val h),by simp [ZMod.card]⟩)
  rw [show ∑ z : ZMod n, (1/2:ℝ) ^ z.val = ∑ j : Fin n, (1/2:ℝ)^j.val from
    e.sum_comp (fun j => (1/2:ℝ)^j.val),Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j)]
  have ht := geom_sum_mul (1/2:ℝ) n
  linarith [show 0 ≤ (1/2:ℝ)^n by positivity]

theorem circle_geometric (n : ℕ) [NeZero n] :
    ∑ z : ZMod n, (1/2:ℝ) ^ Plane.rad z ≤ 3 := by
  have ht (z : ZMod n) :
      (1/2:ℝ)^Plane.rad z ≤ (1/2:ℝ)^z.val + (1/2:ℝ)^(-z).val - if z = 0 then 1 else 0 := by
    by_cases hz : z = 0
    · subst z; simp [Plane.rad]
    let _ : NeZero z := ⟨hz⟩
    rw [ite_eq_right hz,sub_zero,ZMod.val_neg_of_ne_zero,Plane.rad]
    rcases le_total z.val (n-z.val) with h|h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum fun z _ => ht z).trans ?_
  have he : ∑ z : ZMod n, (1/2:ℝ)^(-z).val = ∑ z : ZMod n, (1/2:ℝ)^z.val :=
    Equiv.sum_comp (Equiv.neg (ZMod n)) (fun z => (1/2:ℝ)^z.val)
  rw [sum_sub_distrib,sum_add_distrib,he,sum_ite_eq',ite_eq_left (mem_univ _)]
  linarith [line_geometric n]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S P N : ι → ℕ}
    [∀ i, NeZero (S i)] [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

theorem geometric (x : Point S) :
    ∑ y, (1/2:ℝ) ^ distance x y ≤ 3 ^ Fintype.card ι := by
  let f (i : ι) (z : ZMod (S i)) := (1/2:ℝ)^Plane.rad (z-x i)
  have he (i : ι) : ∑ z, f i z ≤ 3 :=
    ((Equiv.subRight (x i)).sum_comp (fun z => (1/2:ℝ)^Plane.rad z)).le.trans
      (circle_geometric (S i))
  have hf : ∑ y, (1/2:ℝ) ^ distance x y = ∑ y : Point S, ∏ i, f i (y i) := by
    refine sum_congr rfl fun y _ => ?_
    simp only [f,Finset.prod_pow_eq_pow_sum,distance]
  rw [hf,← Fintype.prod_sum f]
  have ht : (∏ i, ∑ z, f i z) ≤ ∏ _ : ι, (3:ℝ) :=
    prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by unfold f; positivity)
      (fun i _ => he i)
  rwa [prod_const,card_univ] at ht

def coordinates (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] :
    Box P N ≃ Point P × Point N :=
  Equiv.ofBijective (fun x => (within P N x,cell P N x))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => cell_ext (congrArg Prod.snd h) (congrArg Prod.fst h),
        by rw [Fintype.card_prod,card_box,card_point,card_point]⟩)

theorem geometric_cells {F : Box P N → ℂ} {C : ℝ} (hC : 0 ≤ C) (x : Box P N)
    (h : ∀ y, ‖F y‖ ≤ C / 2^distance (cell P N x) (cell P N y)) :
    ∑ y, ‖F y‖ ≤ C * (∏ i, P i : ℕ) * (3:ℝ)^Fintype.card ι := by
  refine (sum_le_sum fun y _ => h y).trans ?_
  let f (z : Point P × Point N) := C * (1/2:ℝ)^distance (cell P N x) z.2
  have he : ∀ y, C / 2^distance (cell P N x) (cell P N y) = f (coordinates P N y) := by
    intro y
    change C / 2^_ = C * (1/2:ℝ)^distance (cell P N x) (cell P N y)
    simp [div_eq_mul_inv]
  simp_rw [he]
  rw [(coordinates P N).sum_comp f,Fintype.sum_prod_type]
  simp only [f,← mul_sum,sum_const,card_univ,nsmul_eq_mul,card_point]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (geometric _) (by positivity)

end Torus

end Exciton
