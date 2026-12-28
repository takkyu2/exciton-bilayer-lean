module

public import Exciton.PatchFloor

/-! Commutation relations for the excitation counters, the field and the local contacts. -/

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
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

omit [DecidableEq T] in
theorem projection_conserves (a : T) : Conserves counts (D.P a) := by
  have hh (b : Bool) : Commute (D.P a) (species (Magnet.mass Z) b) := by
    rw [← D.sizes]
    exact Commute.sum_right _ _ _ fun j _ => D.proj_size a j b
  intro i j he
  have hl (b : Bool) : kind b j = kind b i := by
    have ht := congrArg (fun M => M i j) (hh b).eq
    rw [species_diag,mul_diagonal,diagonal_mul,mul_comm] at ht
    exact_mod_cast mul_right_cancel₀ he ht
  exact Prod.ext (hl false).symm (hl true).symm

omit [Fintype T] [DecidableEq T] in
theorem faults_comm (s : Finset T) (h : ∀ a ∈ s, Commute (D.P a) M) :
    Commute (D.faultsAt s) M :=
  Commute.sum_left _ _ _ fun a ha => (Commute.one_left M).sub_left (h a ha)

omit [Fintype T] [DecidableEq T] in
theorem faults_proj (s : Finset T) (a : T) : Commute (D.faultsAt s) (D.P a) :=
  D.faults_comm s fun _ _ => D.proj_commute _ _

omit [Fintype T] [DecidableEq T] in
theorem faults_commute (s q : Finset T) : Commute (D.faultsAt s) (D.faultsAt q) :=
  D.faults_comm s fun _ _ => (D.faults_proj q _).symm

omit [DecidableEq T] in
theorem faults_energy (s : Finset T) : Commute (D.faultsAt s) D.total :=
  D.faults_comm s fun a _ => Commute.sum_right _ _ _ fun b _ =>
    (D.base a).well.projection_commutes (D.commuting a b)

omit [DecidableEq T] in
theorem faults_field (s : Finset T) (f : ℝ → ℝ → ℝ) :
    Commute (D.faultsAt s) (Thermal.source Z f) :=
  D.faults_comm s fun a _ => source_comm (D.projection_conserves a) f

omit [Fintype T] [Fintype ι] in
theorem faults_remote (hr : Routed D.label G g α) (h : ∀ a ∈ s, a ∉ G.ends i) :
    Commute (D.faultsAt s) (bundle α g 0 i) := by
  apply D.faults_comm
  intro a ha
  unfold P
  rw [← (D.piece a).ship_proj]
  exact D.remote_bundle hr (h a ha) _ _

end Layout

end Embed

end Exciton
