module

public import Exciton.GroundLeak
public import Exciton.TangentPair
public import Exciton.StateTangent
public import Exciton.TrackJet

/-! An exact weighted sum of squares for the zero-temperature response difference. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Magnet Filter Topology Winding
open scoped ComplexOrder ComplexConjugate ContDiff
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U : ℝ} {A B : E → ℝ} {M : Mat (Fixed X m)}
open Virtual

theorem rested (h : Connected g U) (hs : UnitState g U M) :
    Rest (centeredDrift (-drift g m U 0) (groundEnergy g m U 0 0))
      (observations X m) U M := by
  have hd : (-drift g m U 0).IsHermitian := by simp [IsHermitian]
  have hp : ∀ x, (observations X m x).IsHermitian := fun _ => O_adj ..
  refine ⟨center_self hd _,hp,hs.positive,?_⟩
  rw [center_loss hp hd]
  apply sub_eq_zero.mpr
  have he := physical h.proper m U 0 0 0 M
  simp only [track,Pi.neg_apply,Winding.path,smul_zero] at he
  apply flat_inj
  rw [← he,flat_smul]
  exact hs.first

theorem response_law (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hs : UnitState g U M) (A : E → ℝ) :
    let D := centeredDrift (-drift g m U 0) (groundEnergy g m U 0 0)
    let T := deriv (track g m U A) 0
    let P := observations X m
    ∃ V : Mat (Fixed X m),
      Virtual.loss D D P P U (V*M) = (T+T)*M ∧
      ((groundCurvature g m U A (-A) - groundCurvature g m U A A : ℝ):ℂ) =
        U • leak P M V := by
  intro D T P
  obtain ⟨R,hR⟩ := state_tangent h hm hs A A rfl
  obtain ⟨S,hS⟩ := state_tangent h hm hs A (-A) (track_jet g m U A).2
  rw [(track_jet g m U A).1] at hS
  have hp : ∀ x, (observations X m x).IsHermitian := fun _ => O_adj ..
  have hd : (-drift g m U 0).IsHermitian := by simp [IsHermitian]
  obtain ⟨hf,_⟩ := hR.forward hS hp hd
  have ht := hR.receipt hS hp hd hs.positive.isHermitian (velocity_self ..)
  let V := -(R+S)*M⁻¹
  have hv : V * M = -(R+S) := by
    unfold V
    rw [Matrix.mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hs.positive.isUnit),mul_one]
  rw [← hv] at hf ht
  exact ⟨V,hf,ht.trans (current_identity (rested h hs) (rested h hs) hf)⟩


end EdgeLimit

end Exciton
