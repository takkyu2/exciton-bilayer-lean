module

public import Exciton.EncloseTail
public import Exciton.EdgeBudget

/-! The exchange window for discarding a positive density of marks uniformly in the volume. -/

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

def densityBudget (d : ℕ) (ρ : ℝ) := ρ/(2*(d+1)*Real.exp 2)

theorem densityBudget_pos (d : ℕ) (hρ : 0 < ρ) : 0 < densityBudget d ρ := by
  unfold densityBudget
  positivity

def rareRadius (p k d : ℕ) (γ b y x ρ : ℝ) :=
  let ε := fixedAccuracy p k d b γ x (densityBudget d ρ)
  min (allowedDew d γ b x ε) (min (hoppingRadius γ b d)
    (min (y*γ*ε) (ρ/(2*(1+x*d*Circuit.overhead (2*b/γ) b (2*d))))))

theorem rareRadius_pos (p k d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (hy : 0 < y)
    (hx : 0 < x) (hρ : 0 < ρ) : 0 < rareRadius p k d γ b y x ρ := by
  have he := fixed_pos p k d b γ x (densityBudget_pos d hρ)
  exact lt_min (allowed_pos d hg hb x he) (lt_min (Embed.radius_pos hg hb d)
    (lt_min (by positivity) (by unfold Circuit.overhead; positivity)))

theorem thermal_small (hg : 0 < γ) (hy : 0 < y) (hl : y ≤ β*t^2)
    (he : 0 < ε) (ht : |t| ≤ 1) (ht' : |t| ≤ y*γ*ε) :
    Real.exp (-(β*γ)) ≤ ε := by
  have hp := hy.trans_le hl
  have hu := pos_of_mul_pos_right hp (le_of_lt (pos_of_mul_pos_left hp (sq_nonneg _)))
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_right _ hu
  have hh : t^2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hv : β*γ ≤ Real.exp (β*γ) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    1 * t^2 ≤ y*γ*ε := by rw [one_mul]; exact hh.trans ht'
    _ ≤ β*t^2*γ*ε := by gcongr
    _ = ε * (β*γ) * t^2 := by ring
    _ ≤ _ := by gcongr

theorem densityBudget_overhead (hg : 0 < γ) (hb : 0 ≤ b) (hy : 0 < y) (hl : y ≤ β*t^2)
    (hx : β*t^2 ≤ x) (hG : G.Degree d)
    (ht : |t| ≤ ρ/(2*(1+x*d*Circuit.overhead (2*b/γ) b (2*d)))) :
    β * (Fintype.card ι * Circuit.remainder b γ (2*d) t) ≤
      Fintype.card T * (ρ/2) := by
  have hx' := hy.trans_le (hl.trans hx)
  have hc : 0 ≤ Circuit.overhead (2*b/γ) b (2*d) := by unfold Circuit.overhead; positivity
  refine (edge_error hG rfl (hy.trans_le hl) hg hb).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [le_div_iff₀ (by positivity)] at ht
  refine le_trans (b:=x*d*Circuit.overhead (2*b/γ) b (2*d)*|t|) (by gcongr) ?_
  linarith [abs_nonneg t]

end Embed.Layout

end Exciton
