module

public import Exciton.SeaFormula

/-! Exact separation of the shifted two-layer kinetic energy and the local repulsion. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


def baseline (g : Net X E) := 2 * bottom (kinetic_adj g)
def freePart (g : Net X E) := liftField (Magnet.shifted (kinetic_adj g))

theorem free_well (g : Net X E) : ∃ γ, Well (freePart g) (both g) γ := by
  obtain ⟨r,h⟩ := sea_well (kinetic_adj g)
  let K := Magnet.shifted (kinetic_adj g)
  let P := occupied g
  have ht : Well K P r := h
  refine ⟨r,?_,both_cut _,?_,ht.pos,?_⟩
  · rw [freePart,IsHermitian,lift_adj,(shifted_hermitian _).eq]
  · change liftField K * channel P P = _
    simp only [liftField,Matrix.add_mul,channel_mul,ht.low,channel_zero_l,channel_zero_r,add_zero]
  have hi : 0 ≤ (1 : Mat (Finset X)) := zero_le_one
  have hz := sub_nonneg.mpr ht.gap
  have hh := add_nonneg (add_nonneg (channel_ge hz hi) (channel_ge hi hz))
    (smul_nonneg ht.pos.le (channel_ge ht.cut.flip.ge ht.cut.flip.ge))
  change r • (1-channel P P) ≤ liftField K
  apply sub_nonneg.mp
  simp only [channel_sub_l,channel_sub_r,channel_real_l,channel_real_r,channel_one] at hh
  rw [liftField]
  convert hh using 1
  module

theorem kinetic_exact (hg : Proper g) (U : ℝ) :
    atHalf g U = freePart g + baseline g • (1 : Mat (Fock X)) + U • onsite X := by
  have he : centeredFlow g U 0 = atHalf g U := by simp [centeredFlow,atHalf]
  have hm : motion g 0 = liftField (oneWay g) := by
    simp [motion,oneWay,weight,lift_sum,lift_real,Complex.coe_smul]
  have h₀ : liftField (0:Mat (Finset X)) = 0 := by simp [liftField]
  have hn (V : Mat (Finset X)) : liftField (-V) = -liftField V := by
    rw [← zero_sub V,lift_sub,h₀,zero_sub]
  have hk : liftField (kinetic g) = -(liftField (oneWay g) + liftField (oneWay g)ᴴ) := by
    rw [kinetic,hn,lift_add]
  rw [← he,centeredFlow_eq hg U 0,hm,lift_adj,freePart,Magnet.shifted,lift_sub,lift_real,
    hk,baseline,onsite]
  have hi : liftField (1:Mat (Finset X)) = (2:ℝ) • (1:Mat (Fock X)) := by
    rw [liftField,channel_one,two_smul]
  rw [hi]
  module

theorem onsite_adj (X : Type) [Fintype X] [DecidableEq X] : (onsite X).IsHermitian := by
  simp [onsite,IsHermitian,conjTranspose_sum,repulsion,lift_adj,channel_adjoint]

theorem bias_adj (X : Type) [Fintype X] [DecidableEq X] : (bias X).IsHermitian := by
  simp [IsHermitian,bias,Magnet.mass,conjTranspose_sum,conjTranspose_kronecker]

end Fermi

end Exciton
