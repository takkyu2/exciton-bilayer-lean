module

public import Exciton.ExteriorTilt

/-! The joint heat generator consists of the spin matrix plus contributions at marked contacts and islands. -/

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

variable {z w c : ℂ} {P : Mat Y}

def amendments (e : Y ≃ D.Config) (s : Finset T) (G : Links T ι) (g : Net Z R)
    (α : R → ι) (δ ϕ : ι → ℝ) (u : ℝ) (F : Finset ι) (z w : ℂ) :=
  D.sourceChange e s z w +
    (-u) • ∑ i ∈ incident G s, D.contactChange e s G g α δ ϕ F i

def jointTrace (G : Links T ι) (V : ι → Mat (Fock Z)) (s : Finset T) (F : Finset ι)
    (r : Finset T) (β t : ℝ) (J L : Mat (Fock Z × Y)) (P : Mat Y) :=
  Expansion.mixed (fun I =>
    (J * innerCopy Y (D.residueAt β (s \ footprint G F) r) *
      exp (innerCopy Y (D.contactCore G V F I β t) + outerCopy (Fock Z) P + L)).trace /
        Fintype.card (Fock Z)) F

theorem source_split (h : Desk.pull e ((-(β*t^2)) • D.network G g α δ ϕ) +
    Desk.pull e (D.spinSource univ (z+w)) = c • 1 + P) (I : Finset ι) :
    D.mixedSource e s z w + D.integrand e s G g α θ δ ϕ β t F I =
      c • 1 + (innerCopy Y (D.contactCore G (bundle α g θ) F I β t) + outerCopy (Fock Z) P +
        D.amendments e s G g α δ ϕ (β*t^2) F z w) := by
  have hh := congrArg (outerCopy (Fock Z)) h
  have he : outerCopy (Fock Z) (1:Mat Y) = 1 := one_kronecker_one
  rw [map_add,map_add,map_smul (outerCopy (Fock Z)) c,he] at hh
  rw [mixedSource,integrand,amendments]
  rw [eq_sub_iff_add_eq.mpr hh]
  abel

theorem joint_formula (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s) (hn : D.Transfer e s N J)
    (h : Desk.pull e ((-(β*t^2)) • D.network G g α δ ϕ) +
      Desk.pull e (D.spinSource univ (z+w)) = c • 1 + P) :
    (Fintype.card (Fock Z):ℂ) * D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) (N * exp (populationSource Z z w)) *
        meanTrace (D.force s) =
      Complex.exp c * D.jointTrace G (bundle α g θ) s F r β t J
        (D.amendments e s G g α δ ϕ (β*t^2) F z w) P := by
  rw [D.field_transfer hr hθ hs hR hn]
  unfold combinedField jointTrace Expansion.mixed
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  dsimp only
  rw [D.source_split h,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left c),
    Ribbon.exp_scalar,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,trace_smul,smul_eq_mul]
  ring

end Embed.Layout

end Exciton
