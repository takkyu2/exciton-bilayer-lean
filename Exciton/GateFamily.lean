module

public import Exciton.Gate
public import Exciton.FaultComm
public import Exciton.Schwarz

/-! Simultaneous holomorphic weights and the exact inactive projection. -/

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

open Expansion

def gates (s : Finset T) (z : T → ℂ) :=
  s.noncommProd (fun a => gate (D.P a) (z a))
    (fun _ _ _ _ _ => gate_comm (D.proj_commute _ _) _ _)

omit [DecidableEq T] [Fintype T] in
theorem gates_empty (z : T → ℂ) : D.gates ∅ z = 1 := noncommProd_empty _ _

omit [DecidableEq T] [Fintype T] in
theorem gates_comm (s : Finset T) (z : T → ℂ) (h : ∀ a ∈ s, Commute M (D.P a)) :
    Commute M (D.gates s z) := by
  apply noncommProd_induction s _ _ (Commute M) (fun _ _ h k => h.mul_right k) (.one_right _)
  exact fun a ha => (h a ha).add_right (((Commute.one_right _).sub_right (h a ha)).smul_right _)

omit [Fintype T] in
theorem gates_insert (ha : a ∉ s) (z : T → ℂ) :
    D.gates (insert a s) z = gate (D.P a) (z a) * D.gates s z := by
  unfold gates
  rw [noncommProd_insert_of_notMem _ _ _ _ ha]

omit [Fintype T] in
theorem gates_apply (s q : Finset T) : D.gates s (mask q) = D.force (s \ q) := by
  induction s using Finset.induction_on with
  | empty => simp [D.gates_empty,D.force_empty]
  | @insert a s ha ih =>
    rw [D.gates_insert ha,ih,gate,mask]
    by_cases h : a ∈ q
    · have he : insert a s \ q = s \ q := by ext; simp; grind
      simp [h,he]
    have he : insert a s \ q = insert a (s \ q) := by ext; simp; grind
    have hk : a ∉ s \ q := fun hi => ha (mem_sdiff.mp hi).1
    rw [ite_eq_right h,zero_smul,add_zero,he,D.force_insert hk]
    exact (D.force_comm (fun _ _ => D.proj_commute _ _)).eq

theorem gates_one : D.gates univ (mask univ) = 1 := by
  rw [D.gates_apply,sdiff_self]
  exact D.force_empty

end Layout

end Embed

end Exciton
