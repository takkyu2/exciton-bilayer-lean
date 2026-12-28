module

public import Exciton.FrozenRatio
public import Exciton.CarryPath

/-! The compensating spin shift returns the two exact particle counts to their prescribed values. -/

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

variable {Q : Mat (Fock Z)}

theorem exchange_section (a : T) (i j : D.Spin a) (he : m+i.val = k+j.val) :
    sectionAt Z k k * D.unit a i j = D.unit a i j * sectionAt Z m m := by
  have h := congrArg Matrix.conjTranspose (D.reach_full j i he.symm)
  rw [conjTranspose_mul,conjTranspose_mul,(section_cut ..).adj.eq,(section_cut ..).adj.eq,
    D.unit_star,Matrix.mul_assoc,D.reach_full i j he] at h
  exact h.symm

theorem diag_section (a : T) (j : D.Spin a) (m : ℕ) :
    Commute (sectionAt Z m m) (D.unit a j j) :=
  D.exchange_section a j j rfl

def still (A : Mat (Fock Z)) (a : T) := ∀ i j, Commute A (D.unit a i j)

namespace Held
variable {D : Layout T Z U}

omit [DecidableEq T] [Fintype T] in
theorem start (D : Layout T Z U) (M : Mat (Fock Z)) : D.Held M 1 ∅ :=
  ⟨⟨isHermitian_one,one_mul _⟩,Commute.one_right _,fun _ => Commute.one_right _,
    fun _ _ _ _ => Commute.one_right _⟩

theorem extend (h : D.Held M Q s) (ha : a ∉ s) (hs : D.still M a) (i : D.Spin a) :
    D.Held M (Q * D.unit a i i) (insert a s) := by
  refine ⟨h.cut.joint (D.unit_cut a i) (h.remote a ha i i).symm,
    h.stable.mul_right (hs i i),fun n => (h.number n).mul_right (D.diag_section a i n),?_⟩
  intro b hb j k
  rw [mem_insert,not_or] at hb
  exact (h.remote b hb.2 j k).mul_right (D.unit_commute hb.1 j k i i)

theorem shift (h : D.Held M Q s) (ha : a ∉ s) (hs : D.still M a)
    (i j : D.Spin a) (he : k+i.val = m+j.val) :
    massOf (partAt k (Q * D.unit a j j)) M = massOf (partAt m (Q * D.unit a i i)) M := by
  have hh : D.unit a j i * D.unit a i j = D.unit a j j := by simp [D.unit_times]
  rw [massOf,massOf,partAt,partAt,← hh,← Matrix.mul_assoc Q,← Matrix.mul_assoc (sectionAt Z k k),
    ← Matrix.mul_assoc (exp M),trace_mul_comm _ (D.unit a i j),
    ← Matrix.mul_assoc,(hs i j).exp_left.symm.eq,Matrix.mul_assoc (exp M),
    ← Matrix.mul_assoc (D.unit a i j),← D.exchange_section _ _ _ he,
    Matrix.mul_assoc (sectionAt Z m m),← Matrix.mul_assoc (D.unit a i j),
    (h.remote a ha i j).eq,Matrix.mul_assoc Q,D.unit_times,ite_eq_left rfl]

end Held
end Layout

end Embed

end Exciton
