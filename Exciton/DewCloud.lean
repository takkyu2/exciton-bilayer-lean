module

public import Exciton.DewTail

/-! Independently marked high states with the gap weight for each excited strong island. -/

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

omit [Fintype T] in
theorem tail_comm (a c : T) (β : ℝ) :
    Commute (D.remainderAt β a) (D.remainderAt β c) := by
  by_cases he : a=c
  · rw [he]
  exact (D.remainder_based _ _).commute (D.remainder_based _ _) (by simpa)

def cloud (β : ℝ) (s : Finset T) :=
  s.noncommProd (D.remainderAt β) (fun _ _ _ _ _ => D.tail_comm _ _ β)

omit [Fintype T] in
@[simp] theorem cloud_empty (β : ℝ) : D.cloud β ∅ = 1 := noncommProd_empty _ _

omit [Fintype T] in
theorem cloud_add (ha : a ∉ s) (β : ℝ) :
    D.cloud β (insert a s) = D.remainderAt β a * D.cloud β s :=
  noncommProd_insert_of_notMem _ _ _ _ ha

omit [Fintype T] in
theorem cloud_bound (hg : D.uniform γ) (hβ : 0 ≤ β) (s : Finset T) :
    ‖D.cloud β s‖ ≤ Real.exp (-(β*γ)) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [D.cloud_add ha,card_insert_of_notMem ha,pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul (D.tail_bound hg hβ a) ih
      (norm_nonneg _) (Real.exp_pos _).le)

omit [Fintype T] in
theorem cloud_based (s : Finset T) (β : ℝ) : Based D.label s (D.cloud β s) :=
  noncommProd_induction s _ _ (Based D.label s) (fun _ _ => Based.times) .one
    fun a ha => (D.remainder_based a β).mono (singleton_subset_iff.mpr ha)

omit [Fintype T] [DecidableEq T] in
theorem force_based (s : Finset T) : Based D.label s (D.force s) :=
  noncommProd_induction s _ _ (Based D.label s) (fun _ _ => Based.times) .one
    fun _ ha => D.P_based (e:=id) ha

def residueAt (β : ℝ) (s r : Finset T) :=
  D.cloud β r * D.force (s \ r)

omit [Fintype T] in
theorem residue_bound (hg : D.uniform γ) (hβ : 0 ≤ β) (s r : Finset T) :
    ‖D.residueAt β s r‖ ≤ Real.exp (-(β*γ))^r.card :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (D.force_cut _).norm_le).trans (D.cloud_bound hg hβ r))

end Layout

end Embed

end Exciton
