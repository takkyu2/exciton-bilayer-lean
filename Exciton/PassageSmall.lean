module

public import Exciton.PassageCost

/-! An arbitrary small parameter per mark, with one radius for every finite volume. -/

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
variable {k : ℕ} {A : Mat (Fock Z)}

def localAccuracy (d k : ℕ) (b γ x ε : ℝ) :=
  ε / (expansionCost d k b γ x)^2

theorem accuracy_pos (d k : ℕ) (b γ x : ℝ) (he : 0 < ε) :
    0 < localAccuracy d k b γ x ε := by
  unfold localAccuracy expansionCost
  positivity

theorem small_marks (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x (localAccuracy d k b γ x ε))
    (hr' : Real.exp (-(β*γ)) ≤ localAccuracy d k b γ x ε)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (hn : Based D.label (footprint G F ∪ r) N)
    (ha : Based D.label (footprint G F ∪ r)ᶜ A) (hA : ‖A‖ ≤ 1) :
    ‖D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) (N*A)‖ ≤
      ε^(F.card+r.card) * ‖N‖ * D.exchangeWeight G (bundle α g θ) (β*t^2) := by
  have hc := expansion_one d k b x hg.1
  have ha' := accuracy_pos d k b γ x he
  have hp : 0 ≤ D.exchangeWeight G (bundle α g θ) (β*t^2) :=
    D.background_nonneg univ (D.gain_adj G (bundle_adj α g θ) _ _)
  refine (D.uniform_mark hr hθ hG hg hb hv hβ ha' hx ht hr' hk subset_union_left
    subset_union_right hn ha hA).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (marks_size G F r)) hp) (by positivity)).trans_eq ?_
  rw [pow_mul,← mul_assoc,mul_right_comm _ ‖N‖,← mul_pow,localAccuracy,
    div_mul_cancel₀ _ (by positivity)]

end Embed.Layout

end Exciton
