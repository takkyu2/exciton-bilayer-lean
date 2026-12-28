module

public import Exciton.OneGap
public import Exciton.CommuteOmission

/-! Cost of a missing ground projector, uniform in the spin interaction strength. -/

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

theorem omission_gap (h : Routed D.label G g α) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hν : 0 ≤ ν) (θ : R → ℝ) (m : ℕ) (a : T) :
    SplitOff (D.biased G (bundle α g θ) w x m ν) (D.omitted G (bundle α g θ) w x m ν a)
      (D.P a) (w*γ) (ν*K) := by
  have hi : ∀ i, |electrons Z i - D.restCount a i| ≤ K :=
    fun i => (D.inside_bound a i).trans (Nat.cast_le.mpr (hK a))
  have hv := bundle_adj α g θ
  exact one_gap (D.biased_self G hv _ _ _ _) (D.omitted_self G hv _ _ _ _ _)
    ((D.piece a).lower hg.1 (hg.2 a)) (D.biased_proj h θ _ _ _ _ a)
    (D.omitted_proj h θ _ _ _ _ _ _) hw (D.remove_identity G _ w x m ν a)
    (D.gain_pos G hv hx _) (D.gain_support G _ x a)
    (tax_le m hν hi) (tax_le m hν fun i => by rw [abs_sub_comm]; exact hi i)

end Layout

end Embed

end Exciton
