module

public import Exciton.GateFamily

/-! Control all endpoint weights at once by a single exponential of the number of excitations. -/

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

variable {z : T → ℂ} {r₀ : ℝ}

omit [Fintype T] in
theorem gates_paid (q s : Finset T) (z : T → ℂ) (v : ℝ)
    (hz : ∀ a ∈ s, ‖z a‖ ≤ Real.exp v) (hr : ∀ a ∉ s, ‖z a‖ ≤ 1) :
    ‖D.gates q z * exp ((-v) • D.faultsAt (q ∩ s))‖ ≤ 1 := by
  induction q using Finset.induction_on with
  | empty => simp [D.gates_empty,faultsAt]
  | @insert a q ha ih =>
    rw [D.gates_insert ha]
    by_cases he : a ∈ s
    · have hw : D.faultsAt (insert a q ∩ s) =
          D.faultsAt (q ∩ s) + (1-D.P a) := by
        have hh : insert a q ∩ s = insert a (q ∩ s) := by ext; simp; grind
        rw [hh,faultsAt,sum_insert (fun h => ha (mem_inter.mp h).1),add_comm]
        rfl
      have hc : Commute (D.faultsAt (q ∩ s)) (1-D.P a) :=
        (Commute.one_right _).sub_right (D.faults_proj _ _)
      have hm := (D.base a).well.cut
      rw [hw,smul_add,add_comm,Matrix.exp_add_of_commute _ _
        ((hc.symm.smul_left _).smul_right _),gate_exp hm,← Matrix.mul_assoc,
        Matrix.mul_assoc _ (D.gates q z)]
      have ht : Commute (gate (D.P a) (↑(Real.exp (-v)))) (D.gates q z) := by
        apply D.gates_comm
        intro c _
        have hh := D.proj_commute a c
        exact hh.add_left (((Commute.one_left _).sub_left hh).smul_left _)
      rw [ht.symm.eq,← Matrix.mul_assoc,gate_mul hm,Matrix.mul_assoc]
      have hn : ‖z a * (↑(Real.exp (-v)):ℂ)‖ ≤ 1 := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
          Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
        exact hz a he
      exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (gate_norm hm hn)).trans ih)
    have hw : insert a q ∩ s = q ∩ s := by ext; simp; grind
    rw [hw,Matrix.mul_assoc]
    exact (norm_mul_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (gate_norm (D.base a).well.cut (hr a he))).trans ih)

end Layout

end Embed

end Exciton
