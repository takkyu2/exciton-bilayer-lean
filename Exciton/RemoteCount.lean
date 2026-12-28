module

public import Exciton.InsideCount
public import Exciton.ExternalField

/-! The omitted electron count and all local energy projections commute with the required observables. -/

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

omit [Fintype T] [DecidableEq T] in
theorem remote_size (he : a ≠ c) (R : Mat (Fock (D.piece a).X)) (b : Bool) :
    Commute (ship (D.piece a).injective R) (D.sizeAt c b) :=
  even_commute _ _ (D.split_sites he) (counts_shade (mass_counts _ _)) R

omit [Fintype T] [DecidableEq T] in
theorem remote_energy (he : a ≠ c) (R : Mat (Fock (D.piece a).X)) :
    Commute (ship (D.piece a).injective R) (D.A c) := by
  unfold A Island.localH
  rw [← ship_isolated (D.piece c).injective]
  exact even_commute _ _ (D.split_sites he)
    (counts_shade (isolated_counts (D.piece c).positive.proper U)) R

omit [Fintype T] [DecidableEq T] in
theorem remote_proj (he : a ≠ c) (R : Mat (Fock (D.piece a).X)) :
    Commute (ship (D.piece a).injective R) (D.P c) :=
  ((D.base c).well.projection_commutes (D.remote_energy he R).symm).symm

theorem remote_rest (a : T) (R : Mat (Fock (D.piece a).X)) :
    Commute (ship (D.piece a).injective R) (levels (D.restCount a)) := by
  rw [D.rest_matrix]
  exact Commute.sum_right _ _ _ fun c hc => D.remote_size (mem_erase.mp hc).1.symm R false

omit [Fintype T] [DecidableEq T] in
theorem energy_size (a c : T) (b : Bool) : Commute (D.A a) (D.sizeAt c b) := by
  unfold A Island.localH
  rw [← ship_isolated (D.piece a).injective]
  by_cases he : a = c
  · subst c
    show _ * _ = _ * _
    rw [sizeAt,← ship_mul,← ship_mul,
      (counts_comm _ (isolated_counts (D.piece a).positive.proper U) b).eq]
  exact D.remote_size he _ _

omit [Fintype T] [DecidableEq T] in
theorem proj_size (a c : T) (b : Bool) : Commute (D.P a) (D.sizeAt c b) :=
  (D.base a).well.projection_commutes (D.energy_size a c b)

end Layout


end Embed

end Exciton
