module

public import Exciton.ResidueGuard

/-! Collecting the error forms without charging a single island twice. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)

variable {z : ι → ℂ}

omit [Fintype T] [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z] in
theorem symm_linear (V : ι → Mat (Fock Z)) (J : Finset ι) :
    symmPart (∑ i ∈ J, V i) = ∑ i ∈ J, symmPart (V i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [symmPart]
  | @insert i J hi ih => rw [sum_insert hi,sum_insert hi,symm_add,ih]

omit [Fintype T] in
theorem faults_packed (hp : Packed G.near J) :
    ∑ i ∈ J, D.faultsAt (G.ends i) = D.faultsAt (footprint G J) := by
  unfold faultsAt footprint
  symm
  apply sum_biUnion
  intro i hi j hj hn
  exact disjoint_right.mpr (fun _ ha => G.away.mp (hp.far G.cover hi hj hn) _ ha)

include h
theorem packed_form (hp : Packed G.near J) (hg : D.uniform γ)
    (ht : |t| ≤ focusRadius d γ b) (hβ : 0 ≤ β) (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b) :
    symmPart (D.gain G V (β*t^2) J) +
      symmPart (∑ i ∈ J, z i • D.residue h β t i) ≤
      (β*(γ/2)) • D.faultsAt (footprint G J) +
        (J.card*(β*t^2*focusShift d γ b)) • (1:Mat (Fock Z)) := by
  have hw (i) (hi : i ∈ J) :=
    (add_le_add (le_refl (symmPart (D.gain G V (β*t^2) {i})))
      (D.small_residue h ht hβ (hz i hi) i)).trans
        (D.guard_limit hβ hg h.size h.bounded (D.single_degree h i) (G.ends i))
  have he := sum_le_sum hw
  simp only [gain,sum_singleton,sum_add_distrib,← symm_linear,← Finset.smul_sum,
    D.faults_packed hp,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at he
  rw [mul_comm _ (↑J.card:ℝ)] at he
  exact he

end Layout

end Embed

end Exciton
