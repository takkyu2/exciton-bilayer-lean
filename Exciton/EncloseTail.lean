module

public import Exciton.EncloseSeries

/-! Truncating by the number of marks, with the physical canonical partition in the denominator. -/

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
variable {m k p j : ℕ} {ν u : ℝ}

def truncated (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ) (m : ℕ)
    (N : Mat (Fock Z)) (j : ℕ) :=
  ∑ F : Finset ι, ∑ r ∈ ((footprint G F)ᶜ).powerset,
    if j ≤ F.card+r.card then 0 else D.coefficient G V β t m N F r

theorem truncate_bound [Nonempty T] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x (fixedAccuracy p k d b γ x ε))
    (hr' : Real.exp (-(β*γ)) ≤ fixedAccuracy p k d b γ x ε)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hm : D.margin m p)
    (hn : ∀ s, D.DividesAcross s N) (hu : 1 ≤ u) (j : ℕ) :
    u^j * ‖(exp (D.thermal (bundle α g θ) β t) * sectionAt Z m m * N).trace -
      D.truncated G (bundle α g θ) β t m N j‖ ≤
        (1+u*ε)^(Fintype.card ι + Fintype.card T) *
          (3 * D.spinZ m (D.network G g α δ ϕ) (β*t^2)) := by
  have hp := D.spinZ_ge hr hθ m (β*t^2)
  have hh := sum_over_marks G (D.coefficient G (bundle α g θ) β t m N) hu he.le
    (mul_nonneg (by norm_num) hp) (fun _ _ => D.coefficient_bound hr hθ hG hg hb hv hβ he hx
      ht hr' hk hm (hn _)) j
  rw [D.canonical_decomposition hr,truncated,← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hu) _)) hh
  refine (norm_sum_le ..).trans (sum_le_sum fun F _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun r _ => ?_)
  split_ifs <;> simp

theorem spin_to_packet (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (ht : |t| ≤ hoppingRadius γ b d) (m : ℕ) :
    D.spinZ m (D.network G g α δ ϕ) (β*t^2) ≤
      Real.exp (β * (Fintype.card ι * Circuit.remainder b γ (2*d) t)) *
        D.packet α g θ m β t := by
  have hh := D.spin_lower hr hθ hG hg hb hv m ht hβ
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← D.packet_eq hr.proper θ α m β t] at hh
  exact hh

end Embed.Layout

end Exciton
