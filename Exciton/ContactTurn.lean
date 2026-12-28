module

public import Exciton.IntervalShade
public import Exciton.IslandCharge

/-! Turning only the two endpoints controls the norm of general local variations. -/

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

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}

def rotateSet (s : Finset T) (u : ℝ) (V : ι → Mat (Fock Z)) (i : ι) :=
  actBy (u • D.faultsAt s) (V i)

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem rotate_norm (hu : |u| ≤ v) (hb : ‖M₀‖ ≤ b)
    (hc : ∀ a ∉ G.ends i, Commute (D.P a) M₀) (s : Finset T) :
    ‖actBy (u • D.faultsAt s) M₀‖ ≤ Real.exp (2*(v*2))*b := by
  have ht : (s ∩ G.ends i).card ≤ 2 := (card_le_card inter_subset_right).trans
    (by simp [Links.ends,G.proper i])
  have he : D.faultsAt s = D.faultsAt (s ∩ G.ends i) + D.faultsAt (s \ G.ends i) := by
    unfold faultsAt
    exact (sum_inter_add_sum_sdiff _ _ _).symm
  have hh : Commute (D.faultsAt (s \ G.ends i)) M₀ :=
    Commute.sum_left _ _ _ (fun a ha => (Commute.one_left _).sub_left (hc a (mem_sdiff.mp ha).2))
  rw [he,smul_add,act_extend (((D.faults_commute _ _).smul_left _).smul_right _) (hh.smul_left _)]
  apply act_bound _ hb
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hu ((D.faults_norm _).trans (by exact_mod_cast ht))
    (norm_nonneg _) ((abs_nonneg _).trans hu)

omit [DecidableEq T] [DecidableEq ι] in
theorem rotate_thermal (s : Finset T) (u τ t y : ℝ) (f : ℝ → ℝ → ℝ) :
    actBy (u • D.faultsAt s) (D.thermal V τ t + y • Thermal.source Z f) =
      D.thermal (D.rotateSet s u V) τ t + y • Thermal.source Z f := by
  obtain ⟨L,hL⟩ := moving_linear (u • D.faultsAt s)
  rw [← hL,thermal,bare,map_add,map_smul,map_smul,map_add,map_smul,map_sum,hL,hL,
    act_trivial ((D.faults_energy s).smul_left _),act_trivial ((D.faults_field s f).smul_left _)]
  simp_rw [hL]
  rfl

end Layout

end Embed

end Exciton
