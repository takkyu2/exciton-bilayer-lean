module

public import Exciton.CovePieces

/-! The near sign sum is bounded independently of the number of generations. -/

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

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {I : Type} [Fintype I] {d₀ : I → ℕ} {V : I → Label → Wind N}
    {f₀ : I → Label → ℝ} {c₀ : I → Point N}
    {T : Tail L J} {σ : I → Label} {r₀ : Wind N → ℝ}

variable {F₁ F₂ : ℕ → Finset (Point N)} {k : ℕ} {τ : Label}
    {z₀ : J × (ι → ℤ)}

theorem sign_sum (k : ℕ) :
    ∑ s : Label, exp (-dropRate k s) ≤ exp (2*exp (-32)*(1/2)^k) := by
  have hv : exp (-((k:ℝ)+62)) ≤ exp (-32)*(1/2)^k := by
    rw [neg_add,exp_add,exp_neg,div_pow,one_pow,one_div,mul_comm (exp (-32))]
    exact mul_le_mul (inv_anti₀ (by positivity) (two_pow_exp k)) (exp_le_exp.mpr (by norm_num)) (exp_pos _).le
      (by positivity)
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [dropRate,bias,neg_zero,exp_zero]
  exact le_trans (by linarith only [hv]) (add_one_le_exp _)

theorem near_sum [DecidableEq I] (hd : SparseTimes d₀) :
    ∑ σ : I → Label, exp (-nearDrop d₀ σ) ≤ 1+leakage := by
  classical
  let f := fun i s => exp (-dropRate (d₀ i) s)
  have h₁ (σ : I → Label) : exp (-nearDrop d₀ σ) = ∏ i, f i (σ i) := by
    rw [nearDrop,← sum_neg_distrib,Real.exp_sum]
  simp_rw [h₁]
  rw [← Fintype.prod_sum f]
  apply (prod_le_prod₀ (f:=fun i => ∑ s, f i s) (s:=univ) (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => sign_sum (d₀ i))).trans
  rw [← Real.exp_sum,← mul_sum]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left exp_32 (by norm_num : (0:ℝ) ≤ 2))
    (show ∑ i, (1/2:ℝ)^d₀ i ≤ 4 from hd) (by positivity) (by positivity)
  exact (exp_le_exp.mpr hh).trans ((exp_bound_div_one_sub_of_interval (by norm_num)
    (by norm_num)).trans (by norm_num [leakage]))

end Exciton.Boreas.Vortex
