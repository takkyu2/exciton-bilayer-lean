module

public import Exciton.EncloseRim
public import Exciton.SpinUpper

/-! Restore the missing islands with a field cost proportional to their number. -/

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

open Defect Coupled
variable {m k p : ℕ} {ν : ℝ}

theorem tax_one (Z : Type) [DecidableEq Z] (m : ℕ) (hν : 0 ≤ ν) :
    Thermal.source Z (taxBoth m ν 0) ≤ tax (electrons Z) m ν := by
  rw [Matrix.le_iff,Thermal.source,tax,Defect.levels,Defect.levels,diagonal_sub]
  refine posSemidef_diagonal_iff.mpr fun i => ?_
  simp only [← Complex.ofReal_sub,taxBoth,electrons,zero_mul,zero_sub]
  norm_cast
  push_cast
  exact sub_nonneg.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) hν))

theorem damped_full (hr : Routed D.label G g α) (θ : R → ℝ) (hx : 0 ≤ x)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hν : 0 ≤ ν) (s : Finset T) (m : ℕ) :
    massOf (D.force sᶜ) (D.dampedOutside G (bundle α g θ) x s m k ν) ≤
      ((4:ℝ)^k)^s.card * (Real.exp (2 * fieldCost k ν s) *
        massOf (D.force univ) (D.biased G (bundle α g θ) 0 x m ν)) := by
  have hd : Disjoint (within G sᶜ) (incident G s) := by
    rw [← far_set]
    exact disjoint_compl_left
  have h₀ := D.damped_adj G (bundle_adj α g θ) x s m k ν
  have hh := D.idle_relative h₀ hk (r:=sᶜ) (s:=s) disjoint_compl_left
    (fun a ha J => (D.gain_idle hr θ x hd a ha J).add_right (D.remote_field ha J _))
  rw [show sᶜ ∪ s = univ by ext a; simp] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← mass_shift]
  refine Defect.mass_le (D.force_cut _) h₀ ?_ ?_ (compress_le (D.force_cut _) ?_)
  · exact (D.force_comm fun a _ => (D.gain_comm hr θ _ _ a).symm).add_left
      (D.outside_force_comm s _ _).symm
  · exact (D.force_comm fun a _ => D.biased_proj hr θ 0 x m ν a).add_left
      ((Commute.one_left _).smul_left _)
  rw [biased,active,neg_zero,zero_smul,zero_add,add_assoc]
  exact add_le_add (D.gain_subset G (bundle_adj α g θ) hx (subset_univ _))
    ((D.flat_upper hk hν m s).trans (add_le_add (tax_one Z m hν) le_rfl))

theorem damped_spin [Nonempty T] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hg : D.uniform γ) (hG : G.Degree d) (hv : Bound α g b)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hm : D.margin m p)
    (hν : Real.exp (-ν) * rate p k x b γ d ≤ 1/2) :
    massOf (D.force univ) (D.biased G (bundle α g θ) 0 x m ν) ≤
      3 * D.spinZ m (D.network G g α δ ϕ) x := by
  obtain ⟨hu,hl⟩ := D.neighbor hr hθ hg hG hv x hk hm
  rw [D.weighted_eq hr hθ,D.weighted_sum]
  refine (untax (fun n => D.spinZ_ge hr hθ n x) (rate_ge _ _ _ _ _ _) hν hu hl D.last).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hν]) (D.spinZ_ge hr hθ m x)

end Embed.Layout

end Exciton
