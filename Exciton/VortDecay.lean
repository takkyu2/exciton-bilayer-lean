module

public import Exciton.VortForms

/-! Geometric decay after conjugating by the spatial weights at scale zero. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze Filter Topology
variable {φ ψ : Wind N → ℝ} {α β γ : ℝ} {w : Point N → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {F : (I → ℝ) → ℝ} {K L : I → I → ℝ}
    {a : I → Point N} {T : Wind N →ₗ[ℝ] (I → ℝ)}

theorem test_line (n : ℕ) [NeZero n] :
    ∑ z : ZMod n, (7/8:ℝ) ^ z.val ≤ 8 := by
  let e : ZMod n ≃ Fin n := Equiv.ofBijective (fun z => ⟨z.val,z.val_lt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => ZMod.val_injective n (congrArg Fin.val h),by simp [ZMod.card]⟩)
  rw [show ∑ z : ZMod n, (7/8:ℝ) ^ z.val = ∑ j : Fin n, (7/8:ℝ)^j.val from
    e.sum_comp (fun j => (7/8:ℝ)^j.val),Fin.sum_univ_eq_sum_range (fun j => (7/8:ℝ)^j)]
  have ht := geom_sum_mul (7/8:ℝ) n
  linarith [show 0 ≤ (7/8:ℝ)^n by positivity]

theorem test_circle (n : ℕ) [NeZero n] :
    ∑ z : ZMod n, (7/8:ℝ) ^ Plane.rad z ≤ 15 := by
  have ht (z : ZMod n) :
      (7/8:ℝ)^Plane.rad z ≤ (7/8:ℝ)^z.val + (7/8:ℝ)^(-z).val - if z = 0 then 1 else 0 := by
    by_cases hz : z = 0
    · subst z; simp [Plane.rad]
    let _ : NeZero z := ⟨hz⟩
    rw [ite_eq_right hz,sub_zero,ZMod.val_neg_of_ne_zero,Plane.rad]
    rcases le_total z.val (n-z.val) with h|h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum fun z _ => ht z).trans ?_
  have he : ∑ z : ZMod n, (7/8:ℝ)^(-z).val = ∑ z : ZMod n, (7/8:ℝ)^z.val :=
    Equiv.sum_comp (Equiv.neg (ZMod n)) (fun z => (7/8:ℝ)^z.val)
  rw [sum_sub_distrib,sum_add_distrib,he,sum_ite_eq',ite_eq_left (mem_univ _)]
  linarith [test_line n]

theorem test_geometric (x : Point N) :
    ∑ y, (7/8:ℝ) ^ distance x y ≤ 15 ^ Fintype.card ι := by
  let f (i : ι) (z : ZMod (N i)) := (7/8:ℝ)^Plane.rad (z-x i)
  have he (i : ι) : ∑ z, f i z ≤ 15 :=
    ((Equiv.subRight (x i)).sum_comp (fun z => (7/8:ℝ)^Plane.rad z)).le.trans
      (test_circle (N i))
  have hf : ∑ y, (7/8:ℝ) ^ distance x y = ∑ y : Point N, ∏ i, f i (y i) := by
    refine sum_congr rfl fun y _ => ?_
    simp only [f,Finset.prod_pow_eq_pow_sum,distance]
  rw [hf,← Fintype.prod_sum f]
  have ht : (∏ i, ∑ z, f i z) ≤ ∏ _ : ι, (15:ℝ) :=
    prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by unfold f; positivity)
      (fun i _ => he i)
  rwa [prod_const,card_univ] at ht


theorem decay_coeff (n : ℕ) :
    (3/4:ℝ)^n * exp (20+(n:ℝ)/8) ≤ exp 20 * (7/8:ℝ)^n := by
  have he : exp (1/8) ≤ 8/7 := by
    have hu := add_one_le_exp (-(1/8))
    rw [exp_neg] at hu
    rw [← inv_le_inv₀ (by norm_num : (0:ℝ) < 8/7) (exp_pos _)]
    linarith
  rw [exp_add,mul_left_comm,show (n:ℝ)/8 = n*(1/8) by ring,exp_nat_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [he]) n) (exp_pos _).le

omit [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem testing.pay (hw : testing w) (x y : Point N) :
    Trails.fall x y * w y ≤ exp 20 * (7/8:ℝ)^distance x y * w x := by
  refine (mul_le_mul_of_nonneg_left (hw.2 x y).2 (Trails.fall_nn _ _)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hw.1 x).le
  simpa only [Trails.fall,rangeD,rad,pow_zero,Nat.cast_one,div_one] using decay_coeff (distance x y)

end Exciton.Boreas.Vortex
