module

public import Exciton.SeaRound
public import Exciton.SeaUniform
public import Exciton.Joint

/-! First-order charge separation in every finite alternating island, without a spin gap hypothesis. -/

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

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}


def floorE (g : Net X E) (U : ℝ) := bottom (atHalf_hermitian g U)
def centered (g : Net X E) (U : ℝ) := Magnet.shifted (atHalf_hermitian g U)

theorem centered_ge (g : Net X E) (U : ℝ) : 0 ≤ centered g U :=
  (lowest_psd (atHalf_hermitian g U)).nonneg

structure ExpansionAt (g : Net X E) (a C r U : ℝ) : Prop where
  upper : floorE g U ≤ tangent g U
  lower : tangent g U - C*U^2 ≤ floorE g U
  off : r • (1-both g) - (C*U^2) • (1:Mat (Fock X)) ≤ centered g U
  gap : (U*(a/2) - C*U^2) • imbalance X ≤ centered g U

theorem expansion (hg : Proper g) (hs : Alternating g L) (ha : 0 < a) (hm : MinWeight g a) :
    ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r ∧ ∀ U : ℝ, 0 ≤ U → U ≤ δ →
      ExpansionAt g a C r U := by
  obtain ⟨δ,C,r,hδ,hC,hr,h⟩ := uniform_form hg hs ha hm
  refine ⟨δ,C,r,hδ,hC,hr,fun U hu hU => ?_⟩
  have hw := h U hu hU
  have hp := hw 0 (by rw [abs_zero]; positivity)
  rw [mul_zero,zero_smul,add_zero] at hp
  have ht : floorE g U ≤ tangent g U := upper hg hs U
  have hi : (floorE g U) • (1 : Mat (Fock X)) ≤ tangent g U • (1:Mat (Fock X)) :=
    smul_le_smul_of_nonneg_right ht zero_le_one
  have hf : 0 ≤ r • (1-both g) := smul_nonneg hr.le (both_cut _).flip.ge
  refine ⟨ht,?_,?_,?_⟩
  · exact lower_of_shift _ (Matrix.le_iff.mp ((le_add_of_nonneg_left hf).trans hp))
  · change _ ≤ atHalf g U - floorE g U • (1 : Mat (Fock X))
    rw [le_sub_iff_add_le]
    apply (add_le_add le_rfl hi).trans
    convert hp using 1
    module
  apply charge_round ((atHalf_conserves hg U).sub ((Conserves.one _).smul _))
    (centered_ge _ _) (by positivity) (by positivity)
  intro b hb
  change _ ≤ atHalf g U - floorE g U • (1 : Mat (Fock X))
  rw [le_sub_iff_add_le]
  apply (add_le_add le_rfl hi).trans
  apply le_trans _ (hw b hb)
  have he := add_le_add (add_le_add hf (le_refl ((tangent g U - C * U ^ 2) •
    (1:Mat (Fock X))))) (le_refl ((U*b) • bias X))
  convert he using 1
  module

theorem charge_gap (hg : Proper g) (hs : Alternating g L) (ha : 0 < a) (hm : MinWeight g a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, 0 ≤ U → U ≤ δ →
      (U*a/4) • imbalance X ≤ centered g U := by
  obtain ⟨δ,C,r,hδ,hC,_,h⟩ := expansion hg hs ha hm
  refine ⟨min δ ((a/4)/C),by positivity,fun U hu hU => ?_⟩
  have he := (le_div_iff₀ hC).mp (le_min_iff.mp hU).2
  exact (smul_le_smul_of_nonneg_right
    (show U*a/4 ≤ U*(a/2)-C*U^2 by nlinarith [mul_le_mul_of_nonneg_left he hu])
    (imbalance_ge X)).trans (h U hu (le_min_iff.mp hU).1).gap

end Fermi

end Exciton
