module

public import Exciton.HelixStrain

/-! Averaging over the common angle outside a partially restored configuration. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}
variable {i j : I} {T B : Finset I} {k : ℕ} {r : ℝ}

def pool (S : Finset I) (x : I → ℝ) (c : ℝ) (j : I) :=
  if j ∈ S then x j else c

def Cycle (F : (I → ℝ) → ℝ) :=
  ∀ x y : I → ℝ, (∀ i, x i = y i ∨ x i = y i + 2*Real.pi) → F x = F y

def Regular (F : (I → ℝ) → ℝ) :=
  ∀ (S : Finset I) (x : I → ℝ), Continuous fun c => F (pool S x c)

def circleAvg (p : ℝ → ℝ) :=
  (∫ c in (0:ℝ)..(2*Real.pi), p c) / (2*Real.pi)

theorem avg_const (x : ℝ) : circleAvg (fun _ => x) = x := by
  rw [circleAvg,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity)]

theorem avg_sub {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) :
    circleAvg (fun c => p c - q c) = circleAvg p - circleAvg q := by
  rw [circleAvg,intervalIntegral.integral_sub (hp.intervalIntegrable ..)
    (hq.intervalIntegrable ..),sub_div]
  rfl

theorem avg_bound {p : ℝ → ℝ} (hp : ∀ x, |p x| ≤ r) : |circleAvg p| ≤ r := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*Real.pi) (f:=p) (fun x _ => (Real.norm_eq_abs _).le.trans (hp x))
  have ht : 0 < 2*Real.pi := by positivity
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos ht] at h
  rwa [circleAvg,abs_div,abs_of_pos ht,div_le_iff₀ ht]

theorem avg_period {p : ℝ → ℝ} (hp : Function.Periodic p (2*Real.pi)) (d : ℝ) :
    circleAvg (fun c => p (c+d)) = circleAvg p := by
  rw [circleAvg,intervalIntegral.integral_comp_add_right,zero_add,add_comm _ d,
    hp.intervalIntegral_add_eq d 0,zero_add]
  rfl

def limb (F : (I → ℝ) → ℝ) (S : Finset I) (x : I → ℝ) :=
  circleAvg fun c => F (pool S x c)

omit [Fintype I] in
theorem Cycle.of_limb (hf : Cycle F) (S : Finset I) : Cycle (limb F S) := by
  intro x y he
  refine congrArg circleAvg (funext fun c => hf _ _ ?_)
  intro i
  by_cases hi : i ∈ S
  · simpa only [pool,ite_eq_left hi] using he i
  exact Or.inl (by simp [pool,hi])

omit [Fintype I] in
theorem Cycle.rigid_limb (hf : Cycle F) (hr : Rigid F) (S : Finset I) :
    Rigid (limb F S) := by
  intro x c
  have hp : Function.Periodic (fun a => F (pool S x a)) (2*Real.pi) := by
    intro a
    refine hf _ _ (fun i => ?_)
    by_cases hi : i ∈ S <;> simp [pool,hi]
  refine Eq.trans ?_ (avg_period hp (-c))
  refine congrArg circleAvg (funext fun a => ?_)
  rw [← hr (pool S x (a+ -c)) c]
  refine congrArg F (funext fun i => ?_)
  simp only [pool,Pi.add_apply]
  split <;> ring

end Knots

end Exciton
