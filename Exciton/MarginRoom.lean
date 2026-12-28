module

public import Exciton.RoomMean

/-! A bulk target supplies a common lower bound on the number of usable components on both sides. -/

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

omit [DecidableEq T] in
theorem lower_ready [Nonempty T] (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (hn : m ≤ n) (M : Mat (Fock Z)) (ha : M.IsHermitian) :
    Fintype.card T * massOf (sectionAt Z (n+1) (n+1)) M ≤
      ((p:ℝ)*K)*(D.room (n+1) n M + D.bad (n+1) M) := by
  have ht : 0 < Fintype.card T := Fintype.card_pos
  have he : D.first ≤ n+1 := by
    by_contra! hh
    have hs := hm.1
    rw [Nat.sub_eq_zero_of_le (by omega),mul_zero] at hs
    omega
  have hs : Fintype.card T ≤ p*(n+1-D.first) := hm.1.trans (Nat.mul_le_mul_left p (by omega))
  have hq : (Fintype.card T:ℝ) ≤ p * (((n+1:ℕ):ℝ)-D.first) := by
    rw [← Nat.cast_sub he]; exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hq (mass_ge (section_cut ..) ha)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.down_mean hK ha n) (Nat.cast_nonneg _)

omit [DecidableEq T] in
theorem raise_ready [Nonempty T] (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (hn : n < m) (M : Mat (Fock Z)) (ha : M.IsHermitian) :
    Fintype.card T * massOf (sectionAt Z n n) M ≤
      ((p:ℝ)*K)*(D.room n (n+1) M + D.bad n M) := by
  have ht : 0 < Fintype.card T := Fintype.card_pos
  have he : n ≤ D.last := by
    by_contra! hh
    have hs := hm.2
    rw [Nat.sub_eq_zero_of_le (by omega),mul_zero] at hs
    omega
  have hs : Fintype.card T ≤ p*(D.last-n) := hm.2.trans (Nat.mul_le_mul_left p (by omega))
  have hq : (Fintype.card T:ℝ) ≤ p * ((D.last:ℝ)-n) := by
    rw [← Nat.cast_sub he]; exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hq (mass_ge (section_cut ..) ha)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.up_mean hK ha n) (Nat.cast_nonneg _)

end Layout

end Embed

end Exciton
