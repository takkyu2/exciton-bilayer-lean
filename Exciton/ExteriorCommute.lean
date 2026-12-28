module

public import Exciton.ExteriorSource

/-! Both charges commute with each microscopic contact, its second order exchange and all thermal marks. -/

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

variable {z w : ℂ} {a : T}

omit [Fintype ι] in
theorem population_link (α : R → ι) (g : Net Z R) (θ : R → ℝ) (i : ι) (b : Bool) :
    Commute (species (Magnet.mass Z) b) (bundle α g θ i) := by
  have hh (x y : Z) : Commute (species (Magnet.mass Z) b) (bondOp x y) := by
    have ht : Conserves Finset.card (singleHop x y) := fun _ _ => singleHop_preserves
    exact (counts_comm _ ((ht.cross (.one _)).add ((Conserves.one _).cross ht)) _).symm
  exact comm_bundle (fun _ _ => hh _ _) (fun _ _ => hh _ _) _

omit [Fintype ι] in
theorem source_link (α : R → ι) (g : Net Z R) (θ : R → ℝ) (i : ι) (z w : ℂ) :
    Commute (populationSource Z z w) (bundle α g θ i) :=
  (((population_link α g θ i false).smul_left z).add_left
    ((population_link α g θ i true).smul_left w)).sub_left ((Commute.one_left _).smul_left _)

omit [DecidableEq T] in
theorem source_island (a : T) (z w : ℂ) :
    Commute (populationSource Z z w) (D.A a) := by
  have hh (b : Bool) : Commute (species (Magnet.mass Z) b) (D.A a) := by
    rw [← D.sizes]
    exact Commute.sum_left _ _ _ fun _ _ => (D.energy_size _ _ _).symm
  exact ((hh false).smul_left z |>.add_left ((hh true).smul_left w)).sub_left
    ((Commute.one_left _).smul_left _)

omit [Fintype ι] in
theorem source_gain (G : Links T ι) (α : R → ι) (g : Net Z R) (θ : R → ℝ)
    (x : ℝ) (F : Finset ι) (z w : ℂ) :
    Commute (populationSource Z z w) (D.gain G (bundle α g θ) x F) :=
  (Commute.sum_right _ _ _ fun i _ => D.second_comm G _ i
    ((D.source_island _ z w).add_right (D.source_island _ z w))
    (source_link α g θ i z w)).smul_right _

omit [Fintype ι] in
theorem source_core (G : Links T ι) (α : R → ι) (g : Net Z R) (θ : R → ℝ)
    (β t : ℝ) (F I : Finset ι) (z w : ℂ) :
    Commute (populationSource Z z w) (D.contactCore G (bundle α g θ) F I β t) :=
  (((Commute.sum_right _ _ _ fun _ _ => D.source_island _ z w).add_right
    ((Commute.sum_right _ _ _ fun i _ => source_link α g θ i z w).smul_right t)).smul_right _).add_right
      (D.source_gain G α g θ _ _ z w)

theorem source_residue (s r : Finset T) (β : ℝ) (z w : ℂ) :
    Commute (populationSource Z z w) (D.residueAt β s r) := by
  have he (a : T) : Commute (populationSource Z z w) (D.P a) :=
    ((D.base a).well.projection_commutes (D.source_island a z w).symm).symm
  refine Commute.mul_right ?_ (D.force_comm fun a _ => he a)
  exact noncommProd_induction r _ _ (Commute (populationSource Z z w))
    (fun _ _ => Commute.mul_right) (.one_right _) fun a _ =>
      ((D.source_island a z w).smul_right (-β)).exp_right.sub_right (he a)

end Embed.Layout

end Exciton
