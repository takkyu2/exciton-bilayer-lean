module

public import Exciton.CargoChain

/-! A mixed test of the dimension-normalized trace on a joint Fock and spin space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Filter Topology Passage
open scoped Kronecker
variable {T ι Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    {j : Z → T} {d : ℕ} {H : ι → Mat (Fock Z)} {t p q u C : ℝ}
    {A B : ι → Mat (Fock Z × Y)}

omit [DecidableEq Z] [DecidableEq Y] in
theorem paired_mean (V : Mat Z) (W : Mat Y) :
    meanTrace (V ⊗ₖ W) = meanTrace V * meanTrace W := by
  rw [meanTrace,trace_kronecker,Fintype.card_prod,Nat.cast_mul,meanTrace,meanTrace]
  ring

def contactTest (F : Finset ι) (J : Mat (Fock Z × Y)) :
    (Finset ι → Mat (Fock Z × Y)) →ₗ[ℂ] ℂ where
  toFun := fun A => Expansion.mixed (fun I => meanTrace (J * A I)) F
  map_add' := by
    intro A B
    simp only [Expansion.mixed,Pi.add_apply,meanTrace,trace_add,add_div,
      mul_add,sum_add_distrib]
  map_smul' := by
    intro z A
    simp only [Expansion.mixed,Pi.smul_apply,Matrix.mul_smul,meanTrace,trace_smul,
      RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem tested (F : Finset ι) (H : Finset ι → Mat (Fock Z))
    (N R : Mat (Fock Z)) (V W : Mat Y) (l : List (Parcel Z)) :
    contactTest F ((N ⊗ₖ V) * innerCopy Y R) (history H l W) =
      Expansion.mixed (fun I => meanTrace (N * R * Passage.chain l Prod.fst
        (fun a => a.2.1) (H I))) F * meanTrace (V*W) := by
  change Expansion.mixed (fun I => meanTrace ((N ⊗ₖ V) * (R ⊗ₖ (1:Mat Y)) *
    history H l W I)) F = _
  simp only [Expansion.mixed,history,← mul_kronecker_mul,Matrix.mul_one,paired_mean,
    Finset.sum_mul,mul_assoc]

omit [Fintype Y] [DecidableEq Y] in
theorem silent_overlay (j : Z → T) (d : ℕ) : Overlay j d 0 0 := by
  exact ⟨Empty,inferInstance,fun _ => ∅,fun _ => 0,by simp⟩

end Embed.Layout

end Exciton
