module

public import Exciton.ShiftMass

/-! The simultaneous low and charge projector commutes with all twisted exchanges. -/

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

theorem low_block (m : ℕ) : D.low m = (slot m * (slot m)ᴴ : Mat (Fock Z)) * D.force univ := by
  rw [D.full_basis,Matrix.mul_sum,low,selected,sum_filter]
  exact sum_congr rfl fun u _ => (D.canonical_unit m u u).symm

theorem low_gain (h : Routed D.label G g α) (θ : R → ℝ) (m : ℕ) (x : ℝ) :
    Commute (D.gain G (bundle α g θ) x univ) (D.low m) := by
  rw [D.low_block]
  refine Commute.mul_right ?_ (D.force_comm fun a _ => (D.gain_comm h θ x _ a).symm)
  exact (Commute.sum_left _ _ _ fun i _ => D.keep_second G m (keep_bundle m α g θ) i).smul_left _

theorem gain_trace (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ) (m : ℕ) (x : ℝ) :
    massOf (D.low m) (D.gain G (bundle α g θ) x univ) =
      D.spinZ m (D.network G g α δ ϕ) x :=
  (D.cluster_action h hθ).low_trace m x

theorem low_at (m : ℕ) (u v : D.Config) :
    D.low m * D.spinUnit u v = if D.filling u = m then D.spinUnit u v else 0 := by
  rw [D.low_block,Matrix.mul_assoc,D.force_unit]
  exact D.canonical_unit m u v

theorem spin_mass (ha : M.IsHermitian) (u : D.Config) :
    0 ≤ massOf (D.spinUnit u u) M := by
  refine mass_ge ⟨D.units_star _ _ _,?_⟩ ha
  rw [D.spin_mul,ite_eq_left rfl]

omit [Fintype T] [DecidableEq T] in
theorem one_norm (a : T) (i j : D.Spin a) : ‖D.unit a i j‖ ≤ 1 := by
  have hp : Cut (D.unit a j j) :=
    ⟨D.unit_star a j j,by rw [D.unit_times,ite_eq_left rfl]⟩
  have he := l2_opNorm_conjTranspose_mul_self (D.unit a i j)
  rw [D.unit_star,D.unit_times,ite_eq_left rfl] at he
  nlinarith [hp.norm_le]

end Layout

end Embed

end Exciton
