module

public import Exciton.PatchForce

/-! Restoring the removed contacts by the Peierls bound on the original fermionic space. -/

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

theorem exterior_mass (hr : Routed D.label G g α) (θ : R → ℝ) (s : Finset T)
    (β t : ℝ) (f : ℝ → ℝ → ℝ) :
    massOf (D.force s) (D.exterior G s (bundle α g θ) β t f) ≤
      (exp (D.thermal (bundle α g θ) β t + D.fieldOut s f)).trace.re := by
  have ha := D.exterior_self G s (bundle_adj α g θ) β t f
  have hb := (D.thermal_adj (bundle_adj α g θ) β t).add
    (show (D.fieldOut s f).IsHermitian from levels_adj _)
  have hp := D.force_cut s
  have hj := peierls ha hb hp (D.exterior_force hr θ s β t f) 0
  rw [D.exterior_split G s _ β t f,add_sub_cancel_left,← D.exterior_split] at hj
  have hz : Thermal.mean (D.exterior G s (bundle α g θ) β t f) (D.force s)
      ((-β) • D.patch G s (bundle α g θ) t) = 0 := by
    rw [map_smul]
    simp [Thermal.mean,D.patch_forced hr,massOf]
  rw [hz,add_zero,add_zero,one_mul,Real.exp_zero,one_mul] at hj
  exact hj.trans ((mass_mono hb hp.le).trans_eq (by simp [massOf]))

theorem exterior_cap (hr : Routed D.label G g α) (θ : R → ℝ) (s : Finset T)
    (β t : ℝ) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν) :
    (exp (D.exterior G s (bundle α g θ) β t f)).trace.re ≤
      ((4:ℝ)^K)^s.card * (Real.exp (fieldCost K ν s) *
        (exp (D.thermal (bundle α g θ) β t + Thermal.source Z f)).trace.re) := by
  refine (D.idle_bound (D.exterior_self G s (bundle_adj α g θ) β t f) hK s
    (fun _ ha J => D.exterior_idle hr ha J θ β t f)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (D.exterior_mass hr θ s β t f).trans (trace_upper
    ((D.thermal_adj (bundle_adj α g θ) β t).add (levels_adj _)) ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (D.move_field hK hν hf s).2

end Layout

end Embed

end Exciton
