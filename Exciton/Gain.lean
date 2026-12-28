module

public import Exciton.OffNetwork

/-! Only the nonnegative gains from incident exchange terms disappear when an island is excited. -/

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

def gain (G : Links T ι) (V : ι → Mat (Fock Z)) (x : ℝ) (s : Finset ι) :=
  (-x) • ∑ i ∈ s, D.second G V i

def localGain (G : Links T ι) (V : ι → Mat (Fock Z)) (x : ℝ) (a : T) :=
  D.gain G V x (G.starAt a)

omit [Fintype ι] [DecidableEq ι] in
theorem gain_pos (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (hx : 0 ≤ x) (s : Finset ι) :
    0 ≤ D.gain G V x s := by
  rw [gain,neg_smul,← smul_neg]
  exact smul_nonneg hx (neg_nonneg.mpr (sum_nonpos fun i _ => D.second_nonpos G hv i))

omit [Fintype ι] [DecidableEq ι] in
theorem gain_adj (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (x : ℝ) (s : Finset ι) :
    (D.gain G V x s).IsHermitian := by
  apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i _ => (D.second_self G hv i).eq

omit [Fintype T] [DecidableEq ι] in
theorem gain_support (G : Links T ι) (V : ι → Mat (Fock Z)) (x : ℝ) (a : T) :
    D.P a * D.localGain G V x a = D.localGain G V x a := by
  rw [localGain,gain,Matrix.mul_smul,Matrix.mul_sum]
  exact congrArg _ (sum_congr rfl fun i hi => D.second_incident (G.in_star.mp hi) _)

omit [Fintype ι] in
theorem gain_comm (h : Routed D.label G g α) (θ : R → ℝ) (x : ℝ) (s : Finset ι) (a : T) :
    Commute (D.P a) (D.gain G (bundle α g θ) x s) :=
  (Commute.sum_right _ _ _ fun i _ =>
    (D.base a).well.projection_commutes (D.energy_second h a i θ)).smul_right _

end Layout


end Embed

end Exciton
