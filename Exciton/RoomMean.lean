module

public import Exciton.ReadyOperator

/-! Capacity for simultaneous particle changes measured directly in the physical canonical state. -/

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

def room (m k : ℕ) (M : Mat (Fock Z)) :=
  mean M (sectionAt Z m m) (D.movableSum m k)
def bad (m : ℕ) (M : Mat (Fock Z)) := mean M (sectionAt Z m m) D.faults

theorem mean_electrons (M : Mat (Fock Z)) (m : ℕ) :
    mean M (sectionAt Z m m) (species (Magnet.mass Z) false) =
      m * massOf (sectionAt Z m m) M := by
  change massOf _ M = _
  rw [Matrix.mul_assoc,electron_total,Matrix.mul_smul,(section_cut Z m m).square,
    massOf,massOf,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq T] in
theorem down_mean (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (ha : M.IsHermitian) (m : ℕ) :
    (((m+1:ℕ):ℝ)-D.first) * massOf (sectionAt Z (m+1) (m+1)) M ≤
      K * (D.room (m+1) m M + D.bad (m+1) M) := by
  have ht := sum_le_sum (s:=univ) fun a _ => D.down_room (hK a) m
  rw [sum_sub_distrib,← sum_smul,← Nat.cast_sum,← Finset.smul_sum,sum_add_distrib,D.sizes] at ht
  have hh := mean_mono ha (section_cut Z (m+1) (m+1)) ht
  rw [map_sub,mean_electrons,map_smul,mean_one M (section_cut ..),map_smul,map_add,
    smul_eq_mul,smul_eq_mul,← sub_mul] at hh
  exact hh

omit [DecidableEq T] in
theorem up_mean (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (ha : M.IsHermitian) (m : ℕ) :
    ((D.last:ℝ)-m) * massOf (sectionAt Z m m) M ≤
      K * (D.room m (m+1) M + D.bad m M) := by
  have ht := sum_le_sum (s:=univ) fun a _ => D.up_room (hK a) m
  rw [sum_sub_distrib,← sum_smul,← Nat.cast_sum,← Finset.smul_sum,sum_add_distrib,D.sizes] at ht
  have hh := mean_mono ha (section_cut Z m m) ht
  rw [map_sub,mean_electrons,map_smul,mean_one M (section_cut ..),map_smul,map_add,
    smul_eq_mul,smul_eq_mul,← sub_mul] at hh
  exact hh

end Layout

end Embed

end Exciton
