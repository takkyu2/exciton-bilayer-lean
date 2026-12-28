module

public import Exciton.Ratio
public import Exciton.Disk

/-! The complex twist derivative in molecule coordinates and its cost. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}

def velocity (d : Pairing X) (x y : X) (b : Bool) (t a : ℝ) (w : ℂ) :=
  speed t a w • step d x y b + speed t (-a) w • step d y x b

def flux (d : Pairing X) (g : Net X E) (A B : E → ℝ) (w : ℂ) (e : E) :=
  velocity d (g.dst e) (g.src e) false (g.amp e) (A e) w +
    velocity d (g.dst e) (g.src e) true (g.amp e) (-B e) w

def flow (d : Pairing X) (g : Net X E) (Ω : Finset E) (A B : E → ℝ)
    (w : ℂ) (l : E → ℂ) := ∑ i ∈ Ω, l i • flux d g A B w i

theorem velocity_deriv (d : Pairing X) (x y : X) (b : Bool) (t a : ℝ) (w : ℂ) :
    HasDerivAt (pairLine d x y b t a) (velocity d x y b t a w) w :=
  ((phase_deriv t a w).smul_const _).add ((phase_deriv t (-a) w).smul_const _)

theorem flux_deriv (d : Pairing X) (g : Net X E) (A B : E → ℝ) (w : ℂ) (i : E) :
    HasDerivAt (fun v => edge d g A B v i) (flux d g A B w i) w := by
  unfold edge flux
  exact (velocity_deriv ..).add (velocity_deriv ..)

theorem flow_deriv (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (A B : E → ℝ)
    (w : ℂ) (l : E → ℂ) :
    HasDerivAt (fun v => model d g Ω U A B v l) (flow d g Ω A B w l) w := by
  unfold model drive flow
  exact ((HasDerivAt.fun_sum fun i _ => (flux_deriv d g A B w i).const_smul (l i)).sub_const
    _).const_add _

theorem flow_diff (d : Pairing X) (g : Net X E) (Ω : Finset E) (A B : E → ℝ)
    (l : E → ℂ) : Differentiable ℂ fun v => flow d g Ω A B v l := by
  unfold flow flux velocity speed phase
  fun_prop

theorem flow_entire (d : Pairing X) (g : Net X E) (Ω : Finset E) (A B : E → ℝ)
    (w : ℂ) : EntireLinks (flow d g Ω A B w) := by
  intro m hm
  exact Differentiable.fun_sum fun i _ => (hm i).smul (differentiable_const _)

theorem cost_velocity (K : Op (Mode X)) (d : Pairing X) (x y : X) (b : Bool)
    (t : ℝ) {a : ℝ} {w : ℂ} (ha : |a| ≤ 1) (hw : ‖w‖ ≤ 1) :
    Cost K 0 (velocity d x y b t a w) (96 * |t|) := by
  refine (((cost_step K d x y b).smul _).add ((cost_step K d y x b).smul _)).mono ?_
  linarith [speed_le t ha hw,speed_le t (show |-a| ≤ 1 by rwa [abs_neg]) hw]

theorem cost_flow (K : Op (Mode X)) (d : Pairing X) (hs : Small g Ω U)
    (ha : Within Ω A B w 1) (hl : Limited l) :
    Cost K 0 (flow d g Ω A B w l) Ω.card := by
  refine (Cost.sum Ω (g := fun _ => 1) ?_).mono (by simp)
  intro i hi
  have h := (cost_velocity K d (g.dst i) (g.src i) false (g.amp i) (ha.1 i hi) ha.2.2.1).add
    (cost_velocity K d (g.dst i) (g.src i) true (g.amp i)
      (show |-B i| ≤ 1 by rw [abs_neg]; exact ha.2.1 i hi) ha.2.2.1)
  apply (h.smul (l i)).mono
  have := mul_le_mul (hl i) (hs.hop i hi) (abs_nonneg _) (by norm_num)
  unfold scale at this
  linarith

end Exciton.Cold
