module

public import Exciton.WeaveReturn
public import Exciton.WeaveNorm

/-! A local product bound for the marked clock contribution. -/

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
open Desk Filter Topology Partitioned Clockwork Coupled
open scoped Kronecker
variable {O E : Type} [Fintype O] [DecidableEq O] {X : O → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    [Fintype E] [DecidableEq E] {n : ℕ} {l : List E} {Q : Finset O}
    {J₁ L : Mat (Fock Z × Word X)} {P W : ∀ i, Mat (X i)}
    {A : E → ∀ i, Mat (X i)}

variable {k : ℕ} {z w : ℂ}

theorem picked_norm (hl : Whole l) (Q : Finset O) (A : E → ∀ i, Mat (X i))
    (S : Finset (Beats E n)) :
    ((rounds l n).map fun p => ‖Partitioned.slice Q (Partitioned.selected A S p)‖).prod =
      ∏ p ∈ S, ‖Partitioned.slice Q (A p.2)‖ := by
  rw [(rounds_full hl n).prod]
  have he (p : Beats E n) : ‖Partitioned.slice Q (Partitioned.selected A S p)‖ =
      if p ∈ S then ‖Partitioned.slice Q (A p.2)‖ else 1 := by
    rw [Partitioned.selected_eq]
    split <;> simp [slice_one]
  simp only [he,← prod_filter]
  simp

theorem patch_run_bound [Nonempty E] (e : Word X ≃ D.Config)
    (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ) (hG : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b) (hβ : 0 ≤ β)
    (he : 0 < ε) (hx : β*t^2 ≤ x) (ht : |t| ≤ allowedDew d γ b x ε)
    (hr' : Real.exp (-(β*γ)) ≤ ε) (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (hz : ‖z‖+‖w‖ ≤ C) (hl : Whole l) (hn : 0 < n)
    (N : Mat (Fock Z)) (W : Mat (Word X)) (P : ∀ i, Mat (X i))
    (A : E → ∀ i, Mat (X i)) (S : Finset (Beats E n))
    (s : Finset T) (F : Finset ι) (r : Finset T) (Q : Finset O) :
    ‖D.patchRun G (bundle α g θ) β t s F r Q (N ⊗ₖ W)
      (D.amendments e s G g α δ ϕ (β*t^2) F z w) P A l S‖ ≤
      ‖volume X Q‖ * (ε^(F.card+r.card) * patchCost d k b γ x C ^ s.card *
        (‖N‖ * ‖W‖ * Real.exp ‖onsite Q P‖) * ∏ p ∈ S, ‖Partitioned.slice Q (A p.2)‖) := by
  rw [patchRun,norm_mul,← picked_norm hl]
  exact mul_le_mul_of_nonneg_left (D.patch_estimate e hr hθ hG hg hb hv hβ he hx ht hr'
    hk hz (fun _ _ => stride_nonneg E n) (round_duration hl hn) N W (onsite Q P)
    (fun p => Partitioned.slice Q (Partitioned.selected A S p)) s F r) (norm_nonneg _)

end Embed.Layout

end Exciton
