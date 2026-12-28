module

public import Exciton.EncloseFull

/-! Uniform choice of the exterior field and the per-island cost in the canonical estimate. -/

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
variable {m k p : ℕ} {ν u : ℝ}

def sectorSlope (p k d : ℕ) (b γ x : ℝ) :=
  Real.log (1+2*rate p k x b γ d)

theorem slope_ge (p k d : ℕ) (b γ x : ℝ) : 0 ≤ sectorSlope p k d b γ x :=
  Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (by norm_num) (rate_ge ..)))

theorem slope_fits (p k d : ℕ) (b : ℝ) (hg : 0 < γ) (hu : 0 ≤ u) (hx : u ≤ x) :
    Real.exp (-sectorSlope p k d b γ x) * rate p k u b γ d ≤ 1/2 := by
  have hn := rate_ge p k x b γ d
  have hh : rate p k u b γ d ≤ rate p k x b γ d := by
    unfold rate ratioAt loadAt
    rw [abs_of_nonneg hu,abs_of_nonneg (hu.trans hx)]
    gcongr
  rw [sectorSlope,Real.exp_neg,Real.exp_log (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith

def numberCost (p k d : ℕ) (b γ x : ℝ) :=
  expansionCost d k b γ x * Real.exp (4*k*sectorSlope p k d b γ x)

theorem number_one (p k d : ℕ) (b x : ℝ) (hg : 0 < γ) :
    1 ≤ numberCost p k d b γ x :=
  one_le_mul_of_one_le_of_one_le (expansion_one d k b x hg)
    (Real.one_le_exp (mul_nonneg (by positivity) (slope_ge ..)))

def sectorWeight (G : Links T ι) (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ)
    (m : ℕ) (u : ℝ) :=
  D.spinZ m (D.network G g α δ ϕ) u / Fintype.card (Fock Z)

theorem canonical_cost [Nonempty T] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hg : D.uniform γ) (hG : G.Degree d) (hv : Bound α g b)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hm : D.margin m p)
    (hu : 0 ≤ u) (hx : u ≤ x) (s : Finset T) (F : Finset ι) :
    D.background sᶜ (D.dampedOutside G (bundle α g θ) u s m k (sectorSlope p k d b γ x)) *
      Real.exp (regionCost s G F d k b γ u) ≤
        numberCost p k d b γ x ^ s.card * (3 * D.sectorWeight G g α δ ϕ m u) := by
  let ν := sectorSlope p k d b γ x
  have hh := D.damped_full hr θ hu hk (slope_ge p k d b γ x) s m
  have hl := D.damped_spin hr hθ hg hG hv hk hm (slope_fits p k d b hg.1 hu hx)
  have he := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (Real.exp_pos _).le) (by positivity))
  have ha := D.spinZ_ge hr hθ m u
  rw [background,Matrix.trace_mul_comm,sectorWeight,← mul_div_assoc,← mul_div_assoc,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (mul_le_mul he (Real.exp_le_exp.mpr (region_le hG hg.1 hu hx s F b k))
    (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [numberCost,expansionCost,mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,
    show 2 * fieldCost k ν s = s.card * (4*(k:ℝ)*ν) by unfold fieldCost; ring]
  unfold ν
  ring

end Embed.Layout

end Exciton
