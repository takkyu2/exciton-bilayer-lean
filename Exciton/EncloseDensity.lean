module

public import Exciton.EncloseQuota

/-! Exponential suppression of a positive density of marks in a physical canonical Gibbs trace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)

open Defect Coupled
variable {m k p j : ℕ} {y u : ℝ}

theorem density_exponent (hG : G.Degree d) (hρ : 0 < ρ) (hj : ρ * Fintype.card T ≤ (j:ℝ))
    (hu : u ≤ Fintype.card T * (ρ/2)) :
    (1+Real.exp 2*densityBudget d ρ)^(Fintype.card ι+Fintype.card T) * Real.exp u ≤
      (Real.exp 2)^j * Real.exp (-(j:ℝ)) := by
  have he := densityBudget_pos d hρ
  have ha : (Fintype.card ι:ℝ) ≤ Fintype.card T * (d:ℝ) := by exact_mod_cast link_count hG
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+Real.exp 2*densityBudget d ρ ≤ Real.exp (Real.exp 2*densityBudget d ρ)
      by rw [add_comm]; exact Real.add_one_le_exp _) _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,
    Nat.cast_add]
  have hv : ((Fintype.card ι:ℝ)+Fintype.card T)*(Real.exp 2*densityBudget d ρ) ≤
      Fintype.card T*(ρ/2) := by
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add ha (le_refl (Fintype.card T:ℝ)))
      (by positivity)) ?_
    unfold densityBudget
    apply le_of_eq
    field_simp
  linarith

theorem rare_tail [Nonempty T] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hy : 0 < y) (hl : y ≤ β*t^2) (hx : β*t^2 ≤ x)
    (hρ : 0 < ρ) (ht : |t| ≤ rareRadius p k d γ b y x ρ)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hm : D.margin m p)
    (hn : ∀ s, D.DividesAcross s N) (hj : ρ * Fintype.card T ≤ (j:ℝ)) :
    ‖((exp (D.thermal (bundle α g θ) β t) * sectionAt Z m m * N).trace -
      D.truncated G (bundle α g θ) β t m N j) / (D.packet α g θ m β t:ℂ)‖ ≤
        3 * Real.exp (-(j:ℝ)) := by
  have hβ := pos_of_mul_pos_left (hy.trans_le hl) (sq_nonneg t)
  have hp := zero_lt_one.trans_le (D.packet_one hr θ (D.margin_in hm).1 (D.margin_in hm).2 β t)
  have hu : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  obtain ⟨ha,hh,hb',hc⟩ : |t| ≤ allowedDew d γ b x (fixedAccuracy p k d b γ x (densityBudget d ρ)) ∧
      |t| ≤ hoppingRadius γ b d ∧ |t| ≤ y*γ*fixedAccuracy p k d b γ x (densityBudget d ρ) ∧
      |t| ≤ ρ/(2*(1+x*d*Circuit.overhead (2*b/γ) b (2*d))) := by
    simpa only [rareRadius,le_min_iff] using ht
  have hz := thermal_small hg.1 hy hl (fixed_pos p k d b γ x (densityBudget_pos d hρ))
    (radius_le hg.1 hb hh).1 hb'
  have h₁ := D.truncate_bound hr hθ hG hg hb hv hβ.le (densityBudget_pos d hρ) hx ha hz hk hm hn hu j
  have h₂ := D.spin_to_packet hr hθ hG hg hb hv hβ.le hh m
  have h₃ := density_exponent hG hρ hj (densityBudget_overhead hg.1 hb hy hl hx hG hc)
  have h₄ := densityBudget_pos d hρ
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (pow_pos (Real.exp_pos 2) j)
  refine h₁.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity)).trans ?_)
  have hd := mul_le_mul_of_nonneg_right h₃ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hp.le)
  convert hd using 1 <;> ring

end Embed.Layout

end Exciton
