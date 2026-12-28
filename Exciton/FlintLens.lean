module

public import Exciton.FlintBoard

/-! Apply the same local angular change to all physical lens measurements in a marked region. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

open Reservoir
namespace Rime

open Flint Helix
variable (a : Point N → ℝ) {o : Point N} {i : BlockId s r N} {j : Rack d s r}
    {κ t F : ℝ} {x y z : ℂ} {O : Finset (Point N)} {θ : BlockId s r N → ℂ}
    {l : List (Event N)} {n : ℕ} {S : Finset (Beats (Event N) n)}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

def weight := Flint.physical (building h hu hw N) (lifts a)

theorem twin (o : Point N) (M : Mat (TreeState d r)) :
    rotate (weight a h hu hw) (treeEmbed h hu hw o M) =
      treeEmbed h hu hw o (roll Coupled.level ((2*a o:ℝ):ℂ) M) := by
  let D := building h hu hw N
  let p := treePlace s r o false
  let q := treePlace s r o true
  let e := treeIndex h hu hw o
  change rotate (Flint.physical D (lifts a)) (D.joinOp p q (M.submatrix e e)) =
    D.joinOp p q ((roll Coupled.level ((2*a o:ℝ):ℂ) M).submatrix e e)
  simp only [joinOp,map_sum,map_smul,Matrix.submatrix_apply,times,Flint.transition,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,compose,roll_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hh : (Coupled.level (e j):ℤ) - Coupled.level (e i) =
      (j.1.val - i.1.val:ℤ) + (j.2.val - i.2.val:ℤ) := Tide.level_diff (count_width (Arm d) s r) i j
  rw [hh,mul_comm (M _ _)]
  congr 2
  simp only [lifts,p,q,treePlace]
  rw [Virtual.phase,Coupled.phase]
  push_cast
  congr 2
  ring

theorem lens_step (o : Point N) (κ : ℝ) (θ : ℂ) :
    rotate (weight a h hu hw) (lens h hu hw o κ θ) =
      lens h hu hw o κ (θ+((2*a o:ℝ):ℂ)) := by
  rw [lens,map_add,Flint.one,twin,map_sub,Helix.identity,rotor_roll,lens]

theorem inner_step (κ : ℝ) (t ψ : ℂ) (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :
    rotate (weight a h hu hw) (innerRead h hu hw κ (noneAt N) t ψ θ Q) =
      innerRead h hu hw κ (noneAt N) t ψ (move a θ) Q := by
  have hl : rotate (weight a h hu hw) ((reports_lens h hu hw κ (θ ∘ spineId s r)).collect Q) =
      (reports_lens h hu hw κ (move a θ ∘ spineId s r)).collect Q := by
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert i Q hi ih =>
      have ha := congrArg (Flint.rotate (weight a h hu hw))
        ((reports_lens h hu hw κ (θ ∘ spineId s r)).collect_insert hi)
      refine ha.trans (Eq.trans ?_ ((reports_lens h hu hw κ (move a θ ∘ spineId s r)).collect_insert hi).symm)
      rw [times,ih]
      exact congrArg (· * _) (lens_step a h hu hw i κ (θ (spineId s r i)))
  have hm : (reports_letters h hu hw κ (noneAt N)).collect Q = 1 := by
    clear hl
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert i Q hi ih =>
      rw [(reports_letters h hu hw κ (noneAt N)).collect_insert hi,ih,physicalLetters,noneAt,physicalLetter,one_mul]
  rw [innerRead,innerRead,hm,times,times,Flint.one,hl,heating]
  unfold weight
  rw [subsource]

end Rime

end Atlas
end Exciton
