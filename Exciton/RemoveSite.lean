module

public import Exciton.Gain
public import Exciton.OneGap

/-! The exponent and its restriction with one island and its incident edges omitted. -/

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

def active (G : Links T ι) (V : ι → Mat (Fock Z)) (w x : ℝ) :=
  (-w) • D.total + D.gain G V x univ

def biased (G : Links T ι) (V : ι → Mat (Fock Z)) (w x : ℝ) (m : ℕ) (ν : ℝ) :=
  D.active G V w x + tax (electrons Z) m ν

def omitted (G : Links T ι) (V : ι → Mat (Fock Z)) (w x : ℝ) (m : ℕ) (ν : ℝ) (a : T) :=
  (-w) • (∑ c ∈ univ.erase a, D.A c) +
    D.gain G V x (univ \ G.starAt a) + tax (D.restCount a) m ν

theorem remove_identity (G : Links T ι) (V : ι → Mat (Fock Z)) (w x : ℝ) (m : ℕ) (ν : ℝ) (a : T) :
    D.biased G V w x m ν =
      D.omitted G V w x m ν a - w • D.A a + D.localGain G V x a +
        (tax (electrons Z) m ν - tax (D.restCount a) m ν) := by
  have hs := sum_sdiff (f:=D.second G V) (subset_univ (G.starAt a))
  rw [biased,active,total,← sum_erase_add _ _ (mem_univ a),gain,← hs,omitted,localGain,gain,gain,
    smul_add,smul_add,neg_smul w (D.A a)]
  abel

omit [DecidableEq ι] in
theorem active_self (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (w x : ℝ) :
    (D.active G V w x).IsHermitian :=
  (D.total_adj.smul (by simp [IsSelfAdjoint])).add (D.gain_adj G hv _ _)

omit [DecidableEq ι] in
theorem biased_self (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (w x : ℝ) (m : ℕ) (ν : ℝ) :
    (D.biased G V w x m ν).IsHermitian :=
  (D.active_self G hv _ _).add (levels_adj _)

theorem omitted_self (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (w x : ℝ)
    (m : ℕ) (ν : ℝ) (a : T) : (D.omitted G V w x m ν a).IsHermitian := by
  have hm : (∑ c ∈ univ.erase a, D.A c).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun c _ => (D.base c).well.adj.eq
  exact ((hm.smul (by simp [IsSelfAdjoint])).add (D.gain_adj G hv _ _)).add (levels_adj _)

end Layout


end Embed

end Exciton
