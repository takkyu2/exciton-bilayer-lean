module

public import Exciton.ScreenDiagonal

/-! The swap fixes every low-band matrix unit, including transitions between different populations. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled Desk
open scoped Kronecker
variable {a c : T} {x y : Z}

omit [Fintype T] [DecidableEq T] in
theorem inter_ascending (a : T) (i j : D.Spin a) (n : ℕ) (hn : i.val = j.val+n) :
    interchange Z (D.unit a i j) = D.unit a i j := by
  induction n generalizing i with
  | zero =>
    have he : i = j := Subtype.ext hn
    rw [he,D.inter_diagonal]
  | succ n ih =>
    let k : D.Spin a := ⟨j.val+n,mem_Icc.mpr
      ⟨(band_lo j).trans (Nat.le_add_right _ _),by have := band_hi i; omega⟩⟩
    have he : D.unit a i k * D.unit a k j = D.unit a i j := by rw [D.unit_times,ite_eq_left rfl]
    rw [← he,map_mul,D.inter_next a (show i.val = k.val+1 from hn),ih k rfl]

omit [Fintype T] [DecidableEq T] in
theorem inter_unit (a : T) (i j : D.Spin a) :
    interchange Z (D.unit a i j) = D.unit a i j := by
  rcases le_total i.val j.val with h|h
  · rw [← D.unit_star a j i,interchange_adjoint,D.inter_ascending a j i (j.val-i.val) (by omega)]
  exact D.inter_ascending a i j (i.val-j.val) (by omega)

omit [Fintype T] [DecidableEq T] in
theorem inter_pair {J : Type} (a c : T) (e : D.Spin a × D.Spin c ≃ J) (M : Mat J) :
    interchange Z (D.insertPair a c e M) = D.insertPair a c e M := by
  change interchange Z (D.joinOp a c (M.submatrix e e)) = D.joinOp a c (M.submatrix e e)
  simp only [joinOp,map_sum,map_smul,map_mul,D.inter_unit]

end Embed.Layout

end Exciton
