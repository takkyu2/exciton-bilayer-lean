module

public import Exciton.ExteriorBonds

/-! An exact mixed trace on the original marked region times an unrestricted spin system. -/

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
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}

def integrand (e : Y ≃ D.Config) (s : Finset T) (G : Links T ι) (g : Net Z R)
    (α : R → ι) (θ : R → ℝ) (δ ϕ : ι → ℝ) (β t : ℝ) (F I : Finset ι) :=
  innerCopy Y (D.contactCore G (bundle α g θ) F I β t) +
    (outerCopy (Fock Z) (Desk.pull e ((-(β*t^2)) • D.network G g α δ ϕ)) +
      (-(β*t^2)) • ∑ i ∈ incident G s, D.contactChange e s G g α δ ϕ F i)

def combine (e : Y ≃ D.Config) (s : Finset T) (G : Links T ι) (g : Net Z R)
    (α : R → ι) (θ : R → ℝ) (δ ϕ : ι → ℝ) (β t : ℝ) (F : Finset ι) (r : Finset T)
    (J : Mat (Fock Z × Y)) :=
  Expansion.mixed (fun I =>
    (J * innerCopy Y (D.residueAt β (s \ footprint G F) r) *
      exp (D.integrand e s G g α θ δ ϕ β t F I)).trace / Fintype.card (Fock Z)) F

theorem exterior_heat (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hs : footprint G F ⊆ s) (hi : I ⊆ F) (β t : ℝ) :
    Commute (D.force sᶜ) (exp (D.contactCore G (bundle α g θ) F I β t +
      D.gain G (bundle α g θ) (β*t^2) Fᶜ)) :=
  (((D.force_based sᶜ).commute (D.core_based hr hθ hs hi β t) disjoint_compl_left).add_right
    (D.force_comm (fun a _ => (D.gain_comm hr θ _ _ a).symm)).symm).exp_right

theorem transfer_trace (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s) (hn : D.Transfer e s N J) (β t : ℝ) :
    (Fintype.card (Fock Z):ℂ) * D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) N * meanTrace (D.force s) =
        D.combine e s G g α θ δ ϕ β t F r J := by
  unfold markedSample combine Expansion.mixed
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun I h => ?_
  have hi := mem_powerset.mp h
  have ha := Transfer.inside e (D.residue_based (u:=footprint G F) hR β)
  have hb := Transfer.inside e (D.core_based hr hθ hs hi β t)
  have hc := D.transfer_gain e hr hθ hs (β*t^2)
  have ht := ((hn.times ha).times (hb.add hc).heat).trace
  dsimp only
  rw [meanTrace,D.residue_split hs hR,← Matrix.mul_assoc N,
    Matrix.mul_assoc _ (D.force sᶜ),(D.exterior_heat hr hθ hs hi β t).eq,
    ← Matrix.mul_assoc,mul_left_comm (Fintype.card (Fock Z):ℂ),
    mul_div_cancel₀ _ (by positivity),mul_assoc,ht]
  rfl

end Embed.Layout

end Exciton
