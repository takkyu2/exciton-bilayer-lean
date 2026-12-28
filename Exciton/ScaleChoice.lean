module

public import Exciton.SpinUpper

/-! Choose a single fugacity penalty on the fixed exchange-temperature scale. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

def spinRadius (p K : ℕ) (x b γ : ℝ) (d : ℕ) :=
  min (hoppingRadius γ b d) (min (x*γ/(4*(K+1:ℝ))) (1 / (2*(1+rate p K x b γ d))))

theorem spinRadius_pos (p K : ℕ) (hx : 0 < x) (hb : 0 ≤ b) (hg : 0 < γ) (d : ℕ) :
    0 < spinRadius p K x b γ d := by
  have := rate_ge p K x b γ d
  exact lt_min (Embed.radius_pos hg hb d) (lt_min (by positivity) (by positivity))

theorem exchange_scale (hx : 0 < x) (he : β*t^2=x) :
    0 < β ∧ 0 < |t| ∧ Real.exp (-(1/|t|)) ≤ |t| := by
  have hz : t ≠ 0 := by rintro rfl; simp at he; linarith
  have ht := abs_pos.mpr hz
  have hp : 0 < β := pos_of_mul_pos_left (he.symm ▸ hx : 0 < β*t^2) (sq_nonneg _)
  refine ⟨hp,ht,?_⟩
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/|t|)) ht.le
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at hh
  nlinarith

theorem scale_choice (hx : 0 < x) (he : β*t^2=x) (ht : |t| ≤ spinRadius p K x b γ d) :
    |t| ≤ hoppingRadius γ b d ∧ 2 * (1/|t| * K) - β/2*γ ≤ -(1/|t|) ∧
      Real.exp (-(1/|t|)) * rate p K x b γ d ≤ 1/2 := by
  obtain ⟨_,hz,hr⟩ := exchange_scale hx he
  obtain ⟨hw,hh⟩ := le_min_iff.mp ht
  obtain ⟨hu,hv⟩ := le_min_iff.mp hh
  have hc := rate_ge p K x b γ d
  refine ⟨hw,?_,(mul_le_mul_of_nonneg_right hr hc).trans ?_⟩
  · rw [le_div_iff₀ (by positivity),← he,← sq_abs] at hu
    apply le_of_mul_le_mul_right _ (pow_pos hz 2)
    field_simp
    nlinarith [mul_nonneg hz.le (Nat.cast_nonneg (α:=ℝ) K)]
  rw [le_div_iff₀ (by positivity)] at hv
  linarith

end Layout

end Embed

end Exciton
