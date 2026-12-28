module

public import Exciton.FlintActivity
public import Exciton.CrestWell
public import Exciton.VortUnits

/-! Unwrap a constant twist on every small ball, with one extra edge at its boundary. -/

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

def inside (j : Point N) (k : ℕ) := univ.filter (fun x => Torus.distance j x ≤ k)

def signed {n : ℕ} (x : ZMod n) : ℝ :=
  if 2*x.val ≤ n then x.val else (x.val:ℝ)-n

theorem signed_next {n : ℕ} [NeZero n] (x : ZMod n) (hx : Plane.rad x * 2 + 2 < n) :
    signed (x+1) - signed x = 1 := by
  have hv := x.val_lt
  unfold Plane.rad at hx
  rw [signed,signed,Plane.plus_one_val]
  split_ifs <;> try omega
  · have he : (x.val:ℝ)+1 = n := by exact_mod_cast (show x.val + 1 = n by omega)
    push_cast; linarith
  all_goals push_cast; ring

def localTilt (P : Axis d → ℕ) (ρ : Axis d → ℝ) (i x : Point N) :=
  ∑ b, (P b:ℝ)*ρ b*signed (x b-i b)

theorem angle_step (hn : ∀ b, 2*k+5 ≤ N b) (i : Point N) :
    chart P ρ (localTilt P ρ i) (inside i k) := by
  intro x b he
  have hx : Torus.distance i x ≤ k+1 := by
    have ht := (distance_step i x b).2
    simp only [inside,mem_filter,mem_univ,true_and] at he
    omega
  have hc : Plane.rad (x b-i b) ≤ k+1 :=
    (single_le_sum (f:=fun a => Plane.rad (x a-i a)) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans hx
  rw [localTilt,localTilt,← sum_sub_distrib,sum_eq_single b]
  · rw [tip_dir,add_sub_right_comm,← mul_sub,signed_next _ (by have := hn b; omega),mul_one]
  · intro j _ hj; rw [tip_ne x hj,sub_self]
  simp

def twice (a : Point N → ℝ) (x : Point N) := 2*a x

omit [∀ i, NeZero (N i)] in
theorem chart.edge {B : Finset (Point N)} (h : chart P ρ a B) {e : Edge N}
    (he : e.1 ∈ B) (t : Point N → ℝ) : angleBond P ρ t e = Trails.slope (t+twice a) e := by
  have hx := h e.1 e.2 (Or.inl he)
  simp only [angleBond,Trails.slope,Pi.add_apply,twice]
  linarith

end Rime

end Atlas
end Exciton
