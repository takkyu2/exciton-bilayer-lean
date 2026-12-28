module

public import Exciton.OmissionMass

/-! Sequential projection charges only the Boltzmann defectCost of an excited component. -/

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

def defectCost (K : ℕ) (ν w γ : ℝ) := 1 + (4:ℝ)^K * Real.exp (2*(ν*K)-w*γ)

theorem defectCost_pos (K : ℕ) (ν w γ : ℝ) : 0 < defectCost K ν w γ := by unfold defectCost; positivity

theorem peel (h : Routed D.label G g α) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hν : 0 ≤ ν) (θ : R → ℝ) (m : ℕ) (ha : a ∉ s) :
    massOf (D.force s) (D.biased G (bundle α g θ) w x m ν) ≤
      defectCost K ν w γ * massOf (D.force (insert a s)) (D.biased G (bundle α g θ) w x m ν) := by
  rw [D.force_insert ha]
  exact (D.omission_gap h hg hK hw hx hν θ m a).compare (D.force_cut s)
    (D.force_comm fun c _ => D.biased_proj h θ w x m ν c)
    (D.force_comm fun c _ => D.omitted_proj h θ w x m ν a c)
    (D.force_comm (s:=s) fun c _ => D.proj_commute a c).symm
    (by positivity) (D.free_mass h ha (hK a) θ w x m ν)

theorem force_mass (h : Routed D.label G g α) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hν : 0 ≤ ν) (θ : R → ℝ) (m : ℕ) (s : Finset T) :
    massOf 1 (D.biased G (bundle α g θ) w x m ν) ≤
      defectCost K ν w γ ^ s.card * massOf (D.force s) (D.biased G (bundle α g θ) w x m ν) := by
  induction s using Finset.induction_on with
  | empty => simp [D.force_empty]
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (D.peel h hg hK hw hx hν θ m ha)
      (pow_nonneg (defectCost_pos _ _ _ _).le _))

end Layout

end Embed

end Exciton
