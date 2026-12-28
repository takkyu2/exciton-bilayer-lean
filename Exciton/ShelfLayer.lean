module

public import Exciton.ShelfRead
public import Exciton.ShelfBalance

/-! Recover a bond extension at complex source, with a uniform geometric tail. -/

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

open Boreas.Vortex Knots Torus.Trails
variable {a : Point N → ℝ} {ρ : Axis d → ℝ} {P : Axis d → ℕ}
    {k m : ℕ} {i j x y : Point N} {t v : Point N → ℝ} {A C : Edge N → ℝ}

variable {W : (Point N → ℝ) → ℝ} {c : ℝ}

theorem tail_bill {B : ℕ → ℝ} {k : ℕ}
    (he : ∀ m, m < k → B m = 0) (hb : ∀ m, |B m| ≤ 4*(1/16:ℝ)^m) (l : ℕ) :
    |∑ m ∈ range l, B m| ≤ 3*fade k := by
  suffices hh : |∑ m ∈ range l, B m| ≤ 3*(fade k - fade (max l k)) by
    linarith [fade_nonneg (max l k)]
  induction l with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases lt_or_ge n k with h|h
    · rw [he n h,add_zero,max_eq_right h]
      rwa [max_eq_right h.le] at ih
    rw [max_eq_left (show k ≤ n+1 by omega)]
    rw [max_eq_left h] at ih
    apply (abs_add_le ..).trans
    unfold fade at *
    rw [pow_succ]
    linarith [hb n,show 0 ≤ (1/16:ℝ)^n by positivity]

def block (W : (Point N → ℝ) → ℝ) (i : Point N) (m : ℕ) :=
  layerAt W Torus.distance i (pre (Point N) i) m

def pile (W : (Point N → ℝ) → ℝ) (i : Point N) (t : Point N → ℝ) :=
  ∑ m ∈ range (last N+1), block W i m t

def board (W : (Point N → ℝ) → ℝ) (i : Point N) (A : Edge N → ℝ) :=
  ∑ m ∈ range (last N+1), transfer (block W i m) i m A

def remake (W : (Point N → ℝ) → ℝ) (A : Edge N → ℝ) := W 0 + ∑ i, board W i A

structure Coating (W : (Point N → ℝ) → ℝ) (c : ℝ) : Prop where
  pos : 0 ≤ c
  tiny : c ≤ 1
  rigid : Rigid W
  layers : ∀ i m, SmallPiece Torus.distance i m c (block W i m)

namespace Coating
variable (coat : Coating W c)
include coat

theorem exact_pile (t : Point N → ℝ) : W t = W 0 + ∑ i, pile W i t :=
  fixed_order coat.rigid Torus.distance t

theorem limits (i : Point N) (m : ℕ) (t : Point N → ℝ) :
    |block W i m t| ≤ (1/16:ℝ)^m :=
  ((coat.layers i m).small t).trans (mul_le_of_le_one_left (by positivity) coat.tiny)

theorem pile_bound (i : Point N) (t : Point N → ℝ) : |pile W i t| ≤ 6 := by
  have he := tail_bill (B:=fun m => block W i m t) (k:=0) (by simp)
    (fun m => by linarith [coat.limits i m t,abs_nonneg (block W i m t)]) (last N+1)
  norm_num [fade] at he
  exact he

theorem board_pile (hg : chart P ρ a (inside i (3*k+4))) (t : Point N → ℝ) :
    |board W i (angleBond P ρ t)-pile W i (t+twice a)| ≤ 3*fade k := by
  unfold board pile
  rw [← sum_sub_distrib]
  apply tail_bill
  · intro m hm
    rw [local_read hg (by omega : m < 3*k+4) (coat.layers i m),sub_self]
  intro m
  unfold Trails.transfer
  apply (abs_sub ..).trans
  exact (add_le_add (coat.limits _ _ _) (coat.limits _ _ _)).trans (by linarith [show 0 ≤ (1/16:ℝ)^m by positivity])

theorem extension : Extends c W (remake W) :=
  widen (G:=fun _ => W) (ξ:=0) coat.pos coat.rigid coat.layers

end Coating

end Rime

end Atlas
end Exciton
