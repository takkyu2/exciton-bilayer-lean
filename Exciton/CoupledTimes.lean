module

public import Exciton.CoupledStrip

/-! Affine complex lines through the simplex of time partitions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

variable {ι : Type} [Fintype ι] {τ σ y : ι → ℝ} {F : (ι → ℂ) → ℂ} {b t : ℝ}

structure Times (τ : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ τ i
  total : ∑ i, τ i = 1

def lengthOne (y : ι → ℝ) := ∑ i, |y i|

def assemble (τ y : ι → ℝ) : ι → ℂ := fun i => (τ i:ℂ) + y i * Complex.I
def mix (τ σ : ι → ℝ) (t : ℝ) := fun i => τ i + t*(σ i - τ i)
def line (τ σ y : ι → ℝ) (z : ℂ) : ι → ℂ :=
  fun i => (τ i:ℂ) + y i * Complex.I + z * ((σ i:ℂ)-τ i)

theorem height_nonneg (y : ι → ℝ) : 0 ≤ lengthOne y := by unfold lengthOne; positivity

def offsetTime (τ σ y : ι → ℝ) (z : ℂ) := fun i => y i + z.im*(σ i - τ i)

omit [Fintype ι] in
theorem split_time (τ σ y : ι → ℝ) (z : ℂ) :
    line τ σ y z = assemble (mix τ σ z.re) (offsetTime τ σ y z) := by
  funext i
  apply Complex.ext <;> simp [line,assemble,mix,offsetTime,Complex.mul_re,Complex.mul_im]

theorem shift_total (h : Times τ) (k : Times σ) (hy : ∑ i, y i = 0) (z : ℂ) :
    ∑ i, offsetTime τ σ y z i = 0 := by
  simp only [offsetTime,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,k.total,h.total,
    hy,sub_self,mul_zero,add_zero]

theorem shift_length (h : Times τ) (k : Times σ) (y : ι → ℝ) (z : ℂ) :
    1 + lengthOne (offsetTime τ σ y z) ≤ (1 + lengthOne y) * (1+2*|z.im|) := by
  have he (i : ι) : |offsetTime τ σ y z i| ≤ |y i| + |z.im| * (σ i + τ i) := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hh := abs_sub (σ i) (τ i)
    rw [abs_of_nonneg (k.pos _),abs_of_nonneg (h.pos _)] at hh
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
  have ht := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,h.total,k.total] at ht
  change lengthOne _ ≤ lengthOne y + _ at ht
  nlinarith [height_nonneg y,abs_nonneg z.im]

structure Regular (F : (ι → ℂ) → ℂ) : Prop where
  analytic : ∀ τ σ y : ι → ℝ, Differentiable ℂ (fun z => F (line τ σ y z))
  bound : ∀ τ σ y : ι → ℝ, Times τ → Times σ →
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F (line τ σ y z)‖ ≤ M

def AtTimes (F : (ι → ℂ) → ℂ) (τ : ι → ℝ) (b : ℝ) :=
  ∀ y : ι → ℝ, ∑ i, y i = 0 → ‖F (assemble τ y)‖ ≤ b * (1 + lengthOne y)

theorem interpolate (hf : Regular F) (h : Times τ) (k : Times σ) (hb : 0 ≤ b)
    (h₁ : AtTimes F τ b) (h₂ : AtTimes F σ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtTimes F (mix τ σ t) (6*b) := by
  intro y hy
  have hp : 0 ≤ b*(1+lengthOne y) := mul_nonneg hb (by linarith [height_nonneg y])
  have he (z : ℂ) (hz : z.re = 0 ∨ z.re = 1) :
      ‖F (line τ σ y z)‖ ≤ b*(1+lengthOne y) * (1+2*|z.im|) := by
    rw [split_time,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (shift_length h k y z) hb)
    have hs := shift_total h k hy z
    rcases hz with hh|hh
    · rw [hh,show mix τ σ 0 = τ by ext; simp [mix]]
      exact h₁ _ hs
    rw [hh,show mix τ σ 1 = σ by ext; simp [mix]]
    exact h₂ _ hs
  have hh := strip (hf.analytic τ σ y) (hf.bound τ σ y h k) hp he ht ht'
  rw [split_time,Complex.ofReal_re,show offsetTime τ σ y t = y by ext; simp [offsetTime],
    ← mul_assoc] at hh
  exact hh

end Coupled

end Exciton
