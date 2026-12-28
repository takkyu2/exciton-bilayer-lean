module

public import Exciton.DewCloud

/-! Exact expansion of any disconnected collection of strong thermal factors. -/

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

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

variable {r₀ : Finset T}

omit [Fintype T] in
theorem residue_off (ha : a ∉ s) (hr : r₀ ⊆ s) (β : ℝ) :
    D.residueAt β (insert a s) r₀ = D.P a * D.residueAt β s r₀ := by
  have hf : a ∉ r₀ := fun h => ha (hr h)
  have hi : insert a s \ r₀ = insert a (s \ r₀) := by ext; simp; grind
  have hc := (D.P_based (e:=id) (a:=a) (mem_singleton_self a)).commute
    (D.cloud_based r₀ β) (by simpa)
  have hj : a ∉ s \ r₀ := fun h => ha (mem_sdiff.mp h).1
  rw [residueAt,hi,D.force_insert hj,
    (D.force_comm (s:=s \ r₀) fun _ _ => D.proj_commute a _).eq.symm,← Matrix.mul_assoc,
    hc.symm.eq,Matrix.mul_assoc]
  rfl

omit [Fintype T] in
theorem residue_on (ha : a ∉ s) (hr : r₀ ⊆ s) (β : ℝ) :
    D.residueAt β (insert a s) (insert a r₀) = D.remainderAt β a * D.residueAt β s r₀ := by
  have hf : a ∉ r₀ := fun h => ha (hr h)
  have hi : insert a s \ insert a r₀ = s \ r₀ := by ext; simp; grind
  rw [residueAt,D.cloud_add hf,hi,Matrix.mul_assoc]
  rfl

omit [Fintype T] in
theorem split_exp (β : ℝ) (s : Finset T) :
    ∑ r₀ ∈ s.powerset, D.residueAt β s r₀ = exp ((-β) • ∑ a ∈ s, D.A a) := by
  induction s using Finset.induction_on with
  | empty => simp [residueAt,D.force_empty]
  | @insert a s ha ih =>
    have hc : Commute ((-β) • D.A a) ((-β) • ∑ c ∈ s, D.A c) :=
      ((Commute.sum_right _ _ _ fun c _ => D.commuting a c).smul_left _).smul_right _
    rw [sum_powerset_insert ha,sum_insert ha,smul_add,Matrix.exp_add_of_commute _ _ hc,← ih,
      Matrix.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro r₀ hr
    rw [D.residue_off ha (mem_powerset.mp hr),D.residue_on ha (mem_powerset.mp hr),← Matrix.add_mul,
      remainderAt,add_comm (D.P a),sub_add_cancel]

end Layout

end Embed

end Exciton
