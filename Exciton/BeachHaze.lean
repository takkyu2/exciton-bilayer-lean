module

public import Exciton.BeachSlope
public import Exciton.TrailGeo

/-! Sum the local edge tail after applying an admissible testing weight. -/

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

variable {z₁ z₂ : Wind N} {U₀ V₀ : Wind N → ℂ} {F₁ F₂ : ℕ → Finset (Point N)}
    {Z₁ : Set (Point N × ℕ)} {S : Finset (Point N)} {l₁ : List (Wind N)}
    {I : Type} [Fintype I] {Q : I → Wind N} {k₀ : I → ℝ}
    {G₁ : Wind N → Wind N} {H₁ : Wind N → Wind N →ₗ[ℝ] Wind N}

variable {u v : Point N → ℝ} {Q₀ : ι → Arc}
    {g₀ : (Edge N → ℝ) → ℝ} {U₁ V₁ : (Edge N → ℝ) → ℂ}
    {r₁ r₂ : Edge N → ℝ}

abbrev haze (x y z : Point N) := Trails.fall x z + Trails.fall y z
abbrev diluted (N : ι → ℕ) [∀ i, NeZero (N i)] (_z : Point N) := 1/√(sizeR N)

theorem diluted_support (hd : Fintype.card ι = 2) :
    SupportedBy (diluted N) (uniformSource N) := by
  intro u _
  rw [uniformSource,stem_norm,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,hd,← mul_sum,diluted]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem price_spread (n : ℕ) :
    (exp (20+(n:ℝ)/8)*(3/4)^n)^2 ≤ 10^20 * (3/4)^n := by
  have h₁ : exp 20 ≤ 10^10 := by
    have hh := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 3 by linarith only [exp_one_lt_d9]) 20
    rw [← exp_nat_mul] at hh
    norm_num at hh
    exact hh.trans (by norm_num)
  have h₂ : exp (1/8) ≤ 8/7 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have h₃ : (exp (1/8)*(3/4))^2 ≤ 3/4 := by
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 3/4)) 2).trans (by norm_num)
  rw [exp_add,show (n:ℝ)/8=n*(1/8:ℝ) by ring,exp_nat_mul,mul_assoc,← mul_pow,mul_pow,
    ← pow_mul,Nat.mul_comm,pow_mul]
  exact mul_le_mul ((pow_le_pow_left₀ (exp_pos _).le h₁ 2).trans (by norm_num))
    (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity) (by positivity)

theorem haze_one (hd : Fintype.card ι = 2) (hu : testing u) (x : Point N) :
    ∑ z, (u z * Trails.fall x z)^2 ≤ 10^22 * u x ^ 2 := by
  have he (z : Point N) :
      (u z * Trails.fall x z)^2 ≤ (u x)^2 * (10^20 * Trails.fall x z) := by
    have hh := (hu.2 x z).2
    rw [rangeD,rad_zero,Nat.cast_one,div_one,mul_comm] at hh
    refine (pow_le_pow_left₀ (mul_nonneg (hu.1 z).le (Trails.fall_nn ..))
      (mul_le_mul_of_nonneg_right hh (Trails.fall_nn x z)) 2).trans ?_
    rw [mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_left (price_spread _) (sq_nonneg _)
  refine (sum_le_sum fun z _ => he z).trans ?_
  rw [← mul_sum,← mul_sum,mul_comm (10^22:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hh := Trails.geometric x
  rw [hd] at hh
  unfold Trails.fall
  linarith only [hh]

end Exciton.Boreas.Vortex
