module

public import Exciton.FloeSelect

/-! A four-term pointwise comparison passes through the pinned integral and the separated labels. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

open Saddle
variable {I : Type} [Fintype I] {v : I → Wind N} {b : I → ℝ}
    {M ξ η τ : ℝ} {φ₀ φ₁ φ₂ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ}

def debit (a b c d : ℝ) : Prop :=
  Saddle.stride*(a-b) ≤ 32*(c+d-Saddle.price*a)

theorem debit.scale {a b c d r : ℝ} (h : debit a b c d) (hr : 0 ≤ r) :
    debit (r*a) (r*b) (r*c) (r*d) := by
  unfold debit at *
  linarith only [mul_le_mul_of_nonneg_left h hr]

theorem GaussianDomain.debit (q : GaussianDomain A N Λ)
    (h : Tame φ) (h₀ : Tame φ₀) (h₁ : Tame φ₁) (h₂ : Tame φ₂)
    (he : ∀ x, debit (shell φ x) (shell φ₀ x) (shell φ₁ x) (shell φ₂ x)) :
    debit (central A Λ v b (shell φ) 0) (central A Λ v b (shell φ₀) 0)
      (central A Λ v b (shell φ₁) 0) (central A Λ v b (shell φ₂) 0) := by
  unfold Vortex.debit central
  rw [← sum_sub_distrib,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => Vortex.debit.scale ?_ (exp_pos _).le
  have ha := q.integrable h.envelope (0+v i)
  have hb := q.integrable h₀.envelope (0+v i)
  have hc := q.integrable h₁.envelope (0+v i)
  have hd := q.integrable h₂.envelope (0+v i)
  unfold Vortex.debit anchored
  erw [← integral_sub ha hb,← integral_add hc hd,← integral_const_mul Saddle.price,
    ← integral_sub (hc.add hd) (ha.const_mul Saddle.price),← integral_const_mul,← integral_const_mul]
  exact integral_mono ((ha.sub hb).const_mul Saddle.stride)
    (((hc.add hd).sub (ha.const_mul Saddle.price)).const_mul 32) fun _ => he _

theorem debit.profit {a b c d : ℝ} (h : debit a b c d)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hg : 32*(exp (log c-log a) + exp (log d-log a) - Saddle.price) ≤ Saddle.error) :
    a ≤ (1+leakage)*b := by
  rw [exp_sub,exp_sub,exp_log ha,exp_log hc,exp_log hd] at hg
  have hh := mul_le_mul_of_nonneg_right hg ha.le
  rw [mul_assoc,sub_mul,add_mul,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ ha.ne'] at hh
  have hu := le_trans h hh
  norm_num [Saddle.stride,Saddle.error,leakage] at hu ⊢
  linarith only [hu,ha]

end Exciton.Boreas.Vortex
