module

public import Exciton.RemoveSite

/-! Forcing additional components is compatible with removal and with the count penalty. -/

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

theorem erase_support (h : Routed D.label G g α) (a : T)
    (J : Mat (Fock (D.piece a).X)) (θ : R → ℝ) (w x : ℝ) (m : ℕ) (ν : ℝ) :
    Commute (ship (D.piece a).injective J) (D.omitted G (bundle α g θ) w x m ν a) := by
  unfold omitted gain
  refine Commute.add_right (Commute.add_right ?_ ?_) (tax_comm (D.remote_rest a J) _ _)
  · exact (Commute.sum_right _ _ _ fun c hc =>
      D.remote_energy (mem_erase.mp hc).1.symm J).smul_right _
  exact (Commute.sum_right _ _ _ fun i hi =>
    D.remote_second h (mt G.in_star.mpr (mem_sdiff.mp hi).2) J θ).smul_right _

theorem biased_proj (h : Routed D.label G g α) (θ : R → ℝ) (w x : ℝ) (m : ℕ) (ν : ℝ) (a : T) :
    Commute (D.biased G (bundle α g θ) w x m ν) (D.P a) := by
  apply Commute.symm
  unfold biased active total
  refine Commute.add_right (Commute.add_right ?_ (D.gain_comm h θ _ _ _)) (tax_comm ?_ m ν)
  · exact (Commute.sum_right _ _ _ fun c _ =>
      (D.base a).well.projection_commutes (D.commuting a c)).smul_right _
  rw [electrons_matrix,← D.sizes]
  exact Commute.sum_right _ _ _ fun _ _ => D.proj_size _ _ _

theorem omitted_proj (h : Routed D.label G g α) (θ : R → ℝ) (w x : ℝ)
    (m : ℕ) (ν : ℝ) (a c : T) :
    Commute (D.omitted G (bundle α g θ) w x m ν a) (D.P c) := by
  apply Commute.symm
  unfold omitted
  refine Commute.add_right (Commute.add_right ?_ (D.gain_comm h θ _ _ _)) (tax_comm ?_ m ν)
  · exact (Commute.sum_right _ _ _ fun i _ =>
      (D.base c).well.projection_commutes (D.commuting c i)).smul_right _
  rw [D.rest_matrix]
  exact Commute.sum_right _ _ _ fun _ _ => D.proj_size _ _ _

end Layout


end Embed

end Exciton
