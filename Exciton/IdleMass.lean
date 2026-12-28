module

public import Exciton.SectionSum

/-! Removing independent blocks under an arbitrary background. -/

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

omit [Fintype T] [DecidableEq T] in
theorem idle_dimension (h : ∀ J, Commute (ship (D.piece a).injective J) M) (ha : a ∉ s)
    :
    (Fintype.card (Fock (D.piece a).X) : ℝ) *
      massOf (D.force s * D.P a) M =
    (Fintype.card (D.Spin a) : ℝ) *
      massOf (D.force s) M := by
  let A := M
  have hc (J : Mat (Fock (D.piece a).X)) :
      Commute (ship (D.piece a).injective J) (exp A * D.force s) := by
    refine Commute.mul_right ?_ (D.outside_force ha J)
    exact Commute.symm (show Through (ship (D.piece a).injective J) A A from
      (h J).symm.eq).exp
  have ht := trace_factor (D.piece a).injective hc
    (bandProj (D.piece a).positive (D.piece a).left)
  rw [(D.piece a).ship_proj,Matrix.trace_mul_comm (D.piece a).proj,
    Matrix.mul_assoc,bandProj,Matrix.trace_mul_comm (frame _ _),frame_unit,Matrix.trace_one] at ht
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,massOf,A,P,Spin]
    using congrArg Complex.re ht

omit [Fintype T] in
theorem idle_mass (h : ∀ J, Commute (ship (D.piece a).injective J) M) (ha : a ∉ s)
    (hK : Fintype.card (D.piece a).X ≤ K)
    (hb : M.IsHermitian) :
    massOf (D.force s) M ≤
      (4:ℝ)^K * massOf (D.force s * D.P a) M := by
  have hd : (Fintype.card (Fock (D.piece a).X):ℝ) ≤ (4:ℝ)^K := by
    simp only [Fock,Fintype.card_prod,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,← mul_pow]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) hK
  let : Nonempty (D.Spin a) := ⟨D.baseConfig a⟩
  have hs : 1 ≤ (Fintype.card (D.Spin a):ℝ) := by
    exact_mod_cast Fintype.card_pos (α:=D.Spin a)
  refine (le_mul_of_one_le_left (mass_ge (D.force_cut s) hb) hs).trans ?_
  rw [← D.idle_dimension h ha,← D.force_insert ha]
  exact mul_le_mul_of_nonneg_right hd (mass_ge (D.force_cut _) hb)


omit [Fintype T] in
theorem idle_bound (hb : M.IsHermitian) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (s : Finset T) (h : ∀ a ∈ s, ∀ J, Commute (ship (D.piece a).injective J) M) :
    (exp M).trace.re ≤ ((4:ℝ)^K)^s.card * massOf (D.force s) M := by
  induction s using Finset.induction_on with
  | empty => simp [D.force_empty,massOf]
  | @insert a s ha ih =>
    refine (ih fun c hc => h c (mem_insert_of_mem hc)).trans ?_
    rw [card_insert_of_notMem ha,pow_succ,mul_assoc,D.force_insert ha]
    exact mul_le_mul_of_nonneg_left
      (D.idle_mass (h a (mem_insert_self ..)) ha (hK a) hb) (by positivity)

end Layout

end Embed

end Exciton
