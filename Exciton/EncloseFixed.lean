module

public import Exciton.EncloseSlope

/-! A volume-independent canonical trace bound for every individual contact and excitation set. -/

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
variable {m k p : ℕ} {ν u : ℝ} {A : Mat (Fock Z)}

theorem canonical_marks [Nonempty T] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hm : D.margin m p)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s)
    (hn : Based D.label s N) (ha : Based D.label sᶜ A) (hA : ‖A‖ ≤ 1) :
    ‖D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) (N*A*sectionAt Z m m)‖ ≤
      ε^(F.card+r.card) * ‖N‖ * (numberCost p k d b γ x ^ s.card *
        (3 * D.sectorWeight G g α δ ϕ m (β*t^2))) := by
  refine (D.canonical_rim hr hθ hG hg hb hv hβ he hx ht hr' hk (slope_ge p k d b γ x)
    hs hR hn ha hA m).trans ?_
  rw [mul_assoc (ε^_ * ‖N‖)]
  exact mul_le_mul_of_nonneg_left (D.canonical_cost hr hθ hg hG hv hk hm (by positivity)
    hx s F) (by positivity)

def fixedAccuracy (p k d : ℕ) (b γ x ε : ℝ) :=
  ε / (numberCost p k d b γ x)^2

theorem fixed_pos (p k d : ℕ) (b γ x : ℝ) (he : 0 < ε) :
    0 < fixedAccuracy p k d b γ x ε := by
  unfold fixedAccuracy numberCost expansionCost
  positivity

theorem fixed_marks [Nonempty T] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x (fixedAccuracy p k d b γ x ε))
    (hr' : Real.exp (-(β*γ)) ≤ fixedAccuracy p k d b γ x ε)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hm : D.margin m p)
    (hn : Based D.label (footprint G F ∪ r) N)
    (ha : Based D.label (footprint G F ∪ r)ᶜ A) (hA : ‖A‖ ≤ 1) :
    ‖D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) (N*A*sectionAt Z m m)‖ ≤
      ε^(F.card+r.card) * ‖N‖ * (3 * D.sectorWeight G g α δ ϕ m (β*t^2)) := by
  have hc := number_one p k d b x hg.1
  have ha' := fixed_pos p k d b γ x he
  have hp : 0 ≤ D.sectorWeight G g α δ ϕ m (β*t^2) :=
    div_nonneg (D.spinZ_ge hr hθ m _) (Nat.cast_nonneg _)
  refine (D.canonical_marks hr hθ hG hg hb hv hβ ha' hx ht hr' hk hm subset_union_left
    subset_union_right hn ha hA).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (marks_size G F r)) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_mul,← mul_assoc,mul_right_comm _ ‖N‖,← mul_pow,fixedAccuracy,
    div_mul_cancel₀ _ (by positivity)]

end Embed.Layout

end Exciton
