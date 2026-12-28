module

public import Exciton.PhaseLaw

/-! The full generator and each contact conserve particle and hole number separately. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C R : Mat I} {D : Mat J} {V : Matrix I J ℂ}


omit [DecidableEq I] in
theorem channel_pair (ha : Commute A B) (hd : Commute C R) :
    Commute (channel A C) (channel B R) := by
  rw [Commute,SemiconjBy,channel_mul,channel_mul,ha.eq,hd.eq]

def species (D : Mat I) (b : Bool) :=
  if b then channel (1:Mat I) D else channel D (1:Mat I)

omit [Fintype I] in
theorem species_adj (ha : A.IsHermitian) (b : Bool) : (species A b).IsHermitian := by
  cases b <;> simp [species,IsHermitian,channel_adjoint,ha.eq]

theorem species_pair (ha : Commute A B) (b : Bool) : Commute (species A b) (channel B B) := by
  cases b
  · exact channel_pair ha (Commute.one_left _)
  exact channel_pair (Commute.one_left _) ha

theorem species_lift (ha : Commute A B) (b : Bool) : Commute (species A b) (liftField B) := by
  cases b
  · exact (channel_pair ha (Commute.refl _)).add_right
      (channel_pair (Commute.one_right _) (Commute.one_left _))
  exact (channel_pair (Commute.one_left _) (Commute.one_right _)).add_right
    (channel_pair (Commute.refl _) ha)

section Total
variable {X Y E T : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype T]

def layers (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :=
  species (counter X Y 1 1)

theorem layers_union (g : Net X E) (f : Net Y T) (U : ℝ) (b : Bool) :
    Commute (unionH g f U) (layers X Y b) := by
  change Commute (liftField (combined g f U) - U • _) _
  exact (species_lift (counter_combined g f U 1 1) b).symm.sub_left
    ((commSum fun i => (species_pair (counter_probes 1 1 i) b).symm).smul_left _)

theorem layers_hop (Z : Matrix X Y ℂ) (b : Bool) :
    Commute (liftField (bridge Z)) (layers X Y b) := by
  have ht := counter_hop 1 1 Z
  rw [sub_self,zero_smul] at ht
  exact (species_lift (A:=counter X Y 1 1) (B:=bridge Z) (sub_eq_zero.mp ht) b).symm

theorem layers_both (Z : Matrix X Y ℂ) (z : ℂ) (b : Bool) :
    Commute (threaded Z z) (layers X Y b) := by
  have ht := commAdj (layers_hop Z b)
  have hd : (layers X Y b).IsHermitian := species_adj (count_hermitian ..) b
  rw [hd.eq] at ht
  exact (((layers_hop Z b).smul_left z).add_left (ht.smul_left z⁻¹)).neg_left

end Total


end Virtual

end Exciton
