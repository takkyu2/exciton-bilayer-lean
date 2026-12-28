module

public import Exciton.SpinNetwork

/-! The corrected energy is Hermitian and preserves the exact number sectors. -/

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

variable {V : ι → Mat (Fock Z)}
omit [Fintype ι] [DecidableEq ι] in
theorem second_self (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (i : ι) :
    (D.second G V i).IsHermitian := by
  have hp := (D.joint G D.automatic i).cut.adj.eq
  simp only [IsHermitian,second,conjTranspose_neg,conjTranspose_mul,hp,
    (hv i).eq,(green_hermitian _).eq,Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem keep_second (G : Links T ι) (m : ℕ) (hv : ∀ i, Commute (V i) (numberBlock Z m))
    (i : ι) : Commute (D.second G V i) (numberBlock Z m) := by
  have hh := D.keep_pair G m i
  have hp := (D.joint G D.automatic i).projection_commutes hh
  have hg : Commute (green (D.pair_adj G i)) (numberBlock Z m) :=
    diagFun_commutes _ _ hh
  exact ((((hp.mul_left (hv i)).mul_left hg).mul_left (hv i)).mul_left hp).neg_left

omit [DecidableEq ι] in
theorem corrected_keep (G : Links T ι) (m : ℕ)
    (hv : ∀ i, Commute (V i) (numberBlock Z m)) (t c : ℝ) :
    Commute (D.corrected G V t c) (numberBlock Z m) :=
  ((D.keep_total m).smul_left _).add_left
    ((Commute.sum_left _ _ _ fun i _ => D.keep_second G m hv i).smul_left _)

omit [DecidableEq ι] in
theorem seconds_self (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) :
    (∑ i, D.second G V i).IsHermitian := by
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i _ => (D.second_self G hv i).eq

omit [DecidableEq ι] in
theorem corrected_self (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (t c : ℝ) :
    (D.corrected G V t c).IsHermitian :=
  (D.total_adj.smul (by simp [IsSelfAdjoint])).add
    ((D.seconds_self G hv).smul (by simp [IsSelfAdjoint]))

theorem network_self (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ) :
    (D.network G g α δ ϕ).IsHermitian :=
  (D.cluster_action h hθ).self (D.seconds_self G (bundle_adj _ _ _))

end Layout


end Embed

end Exciton
