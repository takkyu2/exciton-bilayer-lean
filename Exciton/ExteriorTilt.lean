module

public import Exciton.ExteriorCommute

/-! Exact transfer with arbitrarily tilted populations and an independent insertion. -/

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

variable {z w : ℂ}

def sourceChange (e : Y ≃ D.Config) (s : Finset T) (z w : ℂ) :=
  innerCopy Y (D.subSource s z w) -
    outerCopy (Fock Z) (Desk.pull e (D.spinSource s (z+w)))

def mixedSource (e : Y ≃ D.Config) (s : Finset T) (z w : ℂ) :=
  outerCopy (Fock Z) (Desk.pull e (D.spinSource univ (z+w))) + D.sourceChange e s z w

theorem transfer_source (e : Y ≃ D.Config) (s : Finset T) (z w : ℂ) :
    D.Transfer e s (populationSource Z z w) (D.mixedSource e s z w) := by
  have he : D.spinSource univ (z+w) = D.spinSource s (z+w) + D.spinSource sᶜ (z+w) := by
    ext i j
    simp only [spinSource,Desk.field,Matrix.add_apply,diagonal_apply,
      ← sum_add_sum_compl s (fun a => D.magnetAt a i),Complex.ofReal_add,mul_add]
    split <;> simp
  have hs : populationSource Z z w = D.subSource s z w + D.subSource sᶜ z w := by
    rw [← D.source_sum,subSource,subSource,subSource,sum_add_sum_compl]
  rw [hs,mixedSource,he,map_add,map_add,sourceChange]
  convert (Transfer.inside e (D.source_based s z w)).add
    (Transfer.outside (s:=s) e (D.source_based sᶜ z w) (D.source_action sᶜ z w)) using 1
  change _ = innerCopy Y (D.subSource s z w) +
    outerCopy (Fock Z) (Desk.pull e (D.spinSource sᶜ (z+w)))
  abel

def combinedField (e : Y ≃ D.Config) (s : Finset T) (G : Links T ι) (g : Net Z R)
    (α : R → ι) (θ : R → ℝ) (δ ϕ : ι → ℝ) (β t : ℝ) (F : Finset ι) (r : Finset T)
    (J : Mat (Fock Z × Y)) (z w : ℂ) :=
  Expansion.mixed (fun I =>
    (J * innerCopy Y (D.residueAt β (s \ footprint G F) r) *
      exp (D.mixedSource e s z w + D.integrand e s G g α θ δ ϕ β t F I)).trace /
        Fintype.card (Fock Z)) F

theorem field_transfer (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s) (hn : D.Transfer e s N J) (β t : ℝ) (z w : ℂ) :
    (Fintype.card (Fock Z):ℂ) * D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) (N * exp (populationSource Z z w)) *
        meanTrace (D.force s) = D.combinedField e s G g α θ δ ϕ β t F r J z w := by
  unfold markedSample combinedField Expansion.mixed
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun I h => ?_
  have hi := mem_powerset.mp h
  have ha := Transfer.inside e (D.residue_based (u:=footprint G F) hR β)
  have hb := Transfer.inside e (D.core_based hr hθ hs hi β t)
  have hc := D.transfer_gain e hr hθ hs (β*t^2)
  have ht := ((hn.times ha).times ((D.transfer_source e s z w).add (hb.add hc)).heat).trace
  have hw := (D.source_core G α g θ β t F I z w).add_right
    (D.source_gain G α g θ (β*t^2) Fᶜ z w)
  dsimp only
  rw [meanTrace,Matrix.mul_assoc N,(D.source_residue _ _ _ _ _).exp_left.eq,
    ← Matrix.mul_assoc N,Matrix.mul_assoc _ (exp (populationSource Z z w)),
    D.residue_split hs hR,← Matrix.mul_assoc N,Matrix.mul_assoc _ (D.force sᶜ),
    ← Matrix.mul_assoc (D.force sᶜ),
    ((D.force_comm (fun a _ =>
      ((D.base a).well.projection_commutes (D.source_island a z w).symm).symm)).exp_left).symm.eq,
    Matrix.mul_assoc (exp (populationSource Z z w)),(D.exterior_heat hr hθ hs hi β t).eq,
    ← Matrix.mul_assoc (exp (populationSource Z z w)),← Matrix.exp_add_of_commute _ _ hw,
    ← Matrix.mul_assoc,mul_left_comm (Fintype.card (Fock Z):ℂ),
    mul_div_cancel₀ _ (by positivity),mul_assoc,ht]
  rfl

end Embed.Layout

end Exciton
