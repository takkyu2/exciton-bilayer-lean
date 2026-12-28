module

public import Exciton.ScreenSymmetry

/-! Local charges distinguish the diagonal rank-one low-band projections after interchanging layers. -/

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
theorem inter_orthogonal (a : T) {i k : D.Spin a} (hk : k ≠ i) :
    D.unit a k k * interchange Z (D.unit a i i) = 0 := by
  have hu := congrArg (interchange Z) (D.size_unit a i i false)
  rw [map_mul,D.inter_population,map_smul] at hu
  have he := Matrix.mul_assoc (D.unit a k k) (D.sizeAt a (!false)) (interchange Z (D.unit a i i))
  rw [D.unit_size,hu,Matrix.smul_mul,Matrix.mul_smul] at he
  have hn : (k.val:ℂ) ≠ i.val := by exact_mod_cast (show k.val ≠ i.val from fun h => hk (Subtype.ext h))
  exact (smul_eq_zero.mp (by rw [sub_smul,he,sub_self] :
    ((k.val:ℂ)-i.val) • (D.unit a k k * interchange Z (D.unit a i i)) = 0)).resolve_left
      (sub_ne_zero.mpr hn)

omit [Fintype T] [DecidableEq T] in
theorem inter_diagonal (a : T) (i : D.Spin a) :
    interchange Z (D.unit a i i) = D.unit a i i := by
  have hh := congrArg (interchange Z) (D.unit_in a i i)
  rw [map_mul,D.inter_projection,← D.unit_proj,Matrix.sum_mul,sum_eq_single i] at hh
  · have he := congrArg Matrix.conjTranspose hh
    rw [conjTranspose_mul,← interchange_adjoint,D.unit_star] at he
    have hv := congrArg (interchange Z) hh
    rw [map_mul,interchange_twice] at hv
    exact he.symm.trans hv
  · exact fun _ _ h => D.inter_orthogonal a h
  simp

omit [Fintype T] [DecidableEq T] in
theorem inter_next (a : T) {i j : D.Spin a} (he : i.val = j.val+1) :
    interchange Z (D.unit a i j) = D.unit a i j := by
  have hp := band_size i
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (D.piece a).X by omega)
  have hh := congrArg (interchange Z) (D.bring a x i i j j)
  rw [map_mul,map_mul,D.inter_diagonal,D.inter_diagonal,show interchange Z (D.portOp a x true) =
    D.portOp a x true from inter_ferry ..,D.bring,map_smul] at hh
  exact smul_right_injective _ (D.signal_pos a x he).ne' hh.symm

end Embed.Layout

end Exciton
