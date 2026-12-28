module

public import Exciton.SeaGap
public import Exciton.SingleCharge

/-! The weak-coupling charge lower bound in all physical canonical sectors of an isolated island. -/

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


theorem layer_eq (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) (a : ℝ) :
    layerBias X m a (-a) = a • bias X := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases hi : i = u <;> by_cases hj : j = v <;>
    simp [layerBias,tiltCost,bias,mass_diag,kroneckerMap_apply,hi,hj,Complex.real_smul]
  ring

theorem canonical_charge (hm : groundEnergy g m U 0 0 = floorE g U)
    (ha : 0 ≤ a) (hp : a • imbalance X ≤ centered g U)
    (hn : n ≤ Fintype.card X) (hk : k ≤ Fintype.card X) :
    a * |(n:ℝ)-k| ≤ centeredCost g m n k U := by
  let D := (n:ℝ)-k
  let b := if 0 ≤ D then a else -a
  have he : |b| = a := by unfold b; split <;> simp [abs_of_nonneg ha]
  have hb : b * D = a * |D| := by
    unfold b
    split
    · next h => rw [abs_of_nonneg h]
    next h => rw [abs_of_neg (not_le.mp h),neg_mul,mul_neg]
  have hh := bias_le X b
  rw [he] at hh
  have ht : (lifted g U m (U/2+b) (-(U/2+b)) - floorE g U • 1).PosSemidef := by
    rw [lifted,layer_eq,Matrix.nonneg_iff_posSemidef.symm]
    have hr := sub_nonneg.mpr (hh.trans hp)
    change 0 ≤ (full g U 0 0 - (U / 2) • bias X - floorE g U • (1:Mat (Fock X))) - b • bias X at hr
    convert hr using 1
    module
  have hq := joint_le ht hn hk
  rw [tiltCost] at hq
  rw [centeredCost,hm]
  unfold D at hb
  linarith only [hq,hb]

theorem island_charge (hg : Proper g) (hs : Alternating g L) (ha : 0 < a) (hw : MinWeight g a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, U ≤ δ → Connected g U →
      ∀ m n k : ℕ, Lᶜ.card ≤ m → m ≤ L.card →
        n ≤ Fintype.card X → k ≤ Fintype.card X →
        (U*a/4) * |(n:ℝ)-k| ≤ centeredCost g m n k U := by
  obtain ⟨δ,hδ,h⟩ := charge_gap hg hs ha hw
  refine ⟨δ,hδ,fun U hu h' m n k hl hr hn hk => ?_⟩
  have hp := h'.repels
  exact canonical_charge (global_level h' hs (hl.trans hr) hl hr)
    (by positivity) (h U hp.le hu) hn hk

end Fermi

end Exciton
