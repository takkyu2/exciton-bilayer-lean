module

public import Exciton.SquallBend

/-! From a centered loss along a line to the canonical curvature with precisely the same numbers. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {I J : Type} [Fintype I] [Fintype J] {o : I}
    {r : I × (J → ℤ) → E} {b : I → ℝ} {θ : I → J → ℝ} {c₀ : I → J → ℤ}


def Dip (Z₀ : ℝ → ℝ) (a : ℝ) :=
  ∀ᶠ t in 𝓝 (0:ℝ), Z₀ t + Z₀ (-t) ≤ (2-a*t^2) * Z₀ 0

theorem Gap.line (h : Gap o r b θ) (j : Jet f g H D) (hd : D ≤ 1/16)
    (he : ∀ z, dot (r z) (g 0) = 0) (hi : Fintype.card I ≤ 3) (hj : Fintype.card J ≤ 3)
    (hy : dot y (g 0) = 0) :
    Dip (fun t : ℝ => wound r b f (t • y)) (‖y‖^2/8) := by
  have ht : Continuous (fun t : ℝ => ‖t • y‖) := by fun_prop
  have hu : ‖(0:ℝ) • y‖ < 1/4 := by norm_num
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hu)] with t h₀
  have h₁ : dot (t • y) (g 0) = 0 := by
    rw [dot_swap,map_smul,dot_swap,hy,smul_zero]
  have hx := h.loss j hd he hi hj h₁ h₀.le
  rw [neg_smul,zero_smul]
  convert hx using 2
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem Dip.sum {A : Type} [Fintype A] {Z₀ : A → ℝ → ℝ}
    (h : ∀ i, Dip (Z₀ i) d) : Dip (fun t => ∑ i, Z₀ i t) d := by
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Z₀ i t + Z₀ i (-t) ≤ (2-d*t^2)*Z₀ i 0 :=
    eventually_all.mpr h
  filter_upwards [ht] with t hh
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => hh i

theorem Dip.curvature {X A : Type} [Fintype X] [DecidableEq X] [Fintype A]
    {G : Net X A} {m : ℕ} {U β : ℝ} {r s : A → ℝ}
    (hm : m ≤ Fintype.card X) (hb : 0 < β)
    (h : Dip (fun t : ℝ => Z G m U β (t • r) (t • s)) d) :
    d/β ≤ Exciton.curvature G m U β r s := by
  apply quadratic_test (free_smooth G hm U β r s)
  filter_upwards [h] with t ht
  exact log_pair (R:=fun t : ℝ => Z G m U β (t • r) (t • s)) hb
    (fun _ => Z_pos G hm _ _ _ _) ht


end Exciton.Glaze
