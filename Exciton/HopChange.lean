module

public import Exciton.LocalShift
public import Exciton.FaultDensity

/-! The bare Hamiltonian commutator of a local move costs only the incident hopping. -/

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

omit [Fintype T] [DecidableEq T] in
theorem unit_in (a : T) (i j : D.Spin a) : D.P a * D.unit a i j = D.unit a i j := by
  rw [← D.unit_proj,Matrix.sum_mul]
  simp [D.unit_times]

omit [Fintype T] [DecidableEq T] in
theorem unit_out (a : T) (i j : D.Spin a) : D.unit a i j * D.P a = D.unit a i j := by
  rw [← D.unit_proj,Matrix.mul_sum]
  simp [D.unit_times]

theorem unit_total (a : T) (i j : D.Spin a) :
    Commute (D.total) (D.unit a i j) := by
  refine Commute.sum_left _ _ _ fun c _ => ?_
  by_cases he : a = c
  · subst c
    have hh := congrArg Matrix.conjTranspose (D.unit_low a j i)
    rw [conjTranspose_mul,D.unit_star,(D.base a).well.adj.eq,conjTranspose_zero] at hh
    exact (D.unit_low a i j).trans hh.symm
  exact (D.remote_energy he (atom (D.piece a).positive i j)).symm

theorem local_motion (hr : Routed D.label G g α) (θ : R → ℝ)
    (a : T) (i j : D.Spin a) (t : ℝ) :
    let V := bundle α g θ
    let J := D.unit a i j
    let B := ∑ e ∈ G.starAt a, V e
    D.bare V t * J - J * D.bare V t = t • (B*J - J*B) := by
  intro V J B
  have hc : Commute J (∑ e ∈ univ \ G.starAt a, V e) := by
    refine Commute.sum_right _ _ _ fun e he => D.remote_bundle hr ?_ (atom (D.piece a).positive i j) θ
    exact fun hh => (mem_sdiff.mp he).2 (G.in_star.mpr hh)
  rw [bare,← sum_sdiff (f:=V) (subset_univ (G.starAt a)),Matrix.add_mul,Matrix.mul_add,
    (D.unit_total a i j).eq,add_sub_add_left_eq_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.mul_add,hc.eq,← smul_sub,add_sub_add_left_eq_sub]

end Layout

end Embed

end Exciton
