module

public import Exciton.CountPenalty

/-! The number penalty vanishes exactly in the requested two-layer sector. -/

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

omit [DecidableEq ι] in
theorem active_corrected (G : Links T ι) (V : ι → Mat (Fock Z)) (β t η : ℝ) :
    D.active G V (β*η) (β*t^2) = (-β) • D.corrected G V t η := by
  simp only [corrected,active,gain,smul_add,smul_smul,neg_mul]

theorem reduced_bias (G : Links T ι) (α : R → ι) (g : Net Z R) (θ : R → ℝ) (m : ℕ)
    (β t η ν : ℝ) :
    D.reducedZ G (bundle α g θ) m β t η ≤
      massOf 1 (D.biased G (bundle α g θ) (β*η) (β*t^2) m ν) := by
  have hp : Cut (slot m * (slot m)ᴴ : Mat (Fock Z)) := by
    refine ⟨by simp [IsHermitian],?_⟩
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (slot m)ᴴ,slot_unit,Matrix.one_mul]
  have he := (((close (slot_unit m)
    (D.corrected_keep G m (keep_bundle m α g θ) t η)).real (-β)).add
      (penalty_slot m ν)).exp
  rw [add_zero] at he
  rw [mass_split 1 (slot m * (slot m)ᴴ : Mat (Fock Z)),Matrix.one_mul,Matrix.one_mul]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (mass_ge hp.flip
    (D.biased_self G (bundle_adj _ _ _) _ _ _ _))
  change sumHeat β (corner (slot m) (D.corrected G (bundle α g θ) t η)) = _
  rw [sumHeat,← closed (slot_unit m) he,corner,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc,massOf,biased,D.active_corrected]

end Layout

end Embed

end Exciton
