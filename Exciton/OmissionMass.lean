module

public import Exciton.OmissionGap
public import Exciton.FullBasis

/-! An omitted component loses at most its local dimension on projection. -/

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

theorem free_dimension (h : Routed D.label G g α) (ha : a ∉ s)
    (θ : R → ℝ) (w x : ℝ) (m : ℕ) (ν : ℝ) :
    (Fintype.card (Fock (D.piece a).X) : ℝ) *
      massOf (D.force s * D.P a) (D.omitted G (bundle α g θ) w x m ν a) =
    (Fintype.card (D.Spin a) : ℝ) *
      massOf (D.force s) (D.omitted G (bundle α g θ) w x m ν a) := by
  let A := D.omitted G (bundle α g θ) w x m ν a
  have hc (J : Mat (Fock (D.piece a).X)) :
      Commute (ship (D.piece a).injective J) (exp A * D.force s) := by
    refine Commute.mul_right ?_ (D.outside_force ha J)
    exact Commute.symm (show Through (ship (D.piece a).injective J) A A from
      (D.erase_support h a J θ w x m ν).symm.eq).exp
  have ht := trace_factor (D.piece a).injective hc
    (bandProj (D.piece a).positive (D.piece a).left)
  rw [(D.piece a).ship_proj,Matrix.trace_mul_comm (D.piece a).proj,
    Matrix.mul_assoc,bandProj,Matrix.trace_mul_comm (frame _ _),frame_unit,Matrix.trace_one] at ht
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,massOf,A,P,Spin]
    using congrArg Complex.re ht

theorem free_mass (h : Routed D.label G g α) (ha : a ∉ s)
    (hK : Fintype.card (D.piece a).X ≤ K)
    (θ : R → ℝ) (w x : ℝ) (m : ℕ) (ν : ℝ) :
    massOf (D.force s) (D.omitted G (bundle α g θ) w x m ν a) ≤
      (4:ℝ)^K * massOf (D.force s * D.P a) (D.omitted G (bundle α g θ) w x m ν a) := by
  have hd : (Fintype.card (Fock (D.piece a).X):ℝ) ≤ (4:ℝ)^K := by
    simp only [Fock,Fintype.card_prod,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,← mul_pow]
    norm_num
    exact pow_le_pow_right₀ (by norm_num) hK
  let : Nonempty (D.Spin a) := ⟨D.baseConfig a⟩
  have hs : 1 ≤ (Fintype.card (D.Spin a):ℝ) := by
    exact_mod_cast Fintype.card_pos (α:=D.Spin a)
  have hb := D.omitted_self G (bundle_adj α g θ) w x m ν a
  refine (le_mul_of_one_le_left (mass_ge (D.force_cut s) hb) hs).trans ?_
  rw [← D.free_dimension h ha θ w x m ν,← D.force_insert ha]
  exact mul_le_mul_of_nonneg_right hd (mass_ge (D.force_cut _) hb)

end Layout

end Embed

end Exciton
