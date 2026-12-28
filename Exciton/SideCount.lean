module

public import Exciton.WeightedCount

/-! The single-species contact changes the two charge counters by opposite units. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

def fees (u v : ℝ) : X ⊕ Y → ℝ := Sum.elim (fun _ => u) (fun _ => v)

def counter (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (u v : ℝ) :=
  countField (fields X Y) (fees u v)

theorem counter_eq (u v : ℝ) :
    counter X Y u v = u • (Magnet.mass X ⊗ₖ 1) + v • (1 ⊗ₖ Magnet.mass Y) := by
  simp only [counter,countField,Fintype.sum_sum_type,fees,Sum.elim_inl,Sum.elim_inr,
    first_side,last_side,← Finset.smul_sum,Magnet.mass,kron_sum_left,kron_sum_right]

theorem counter_hop (u v : ℝ) (C : Matrix X Y ℂ) :
    bracket (counter X Y u v) (bridge C) = (u-v) • bridge C := by
  simp only [counter,bridge_fields,map_sum,map_smul,(fields_car X Y).charge,fees,
    Sum.elim_inl,Sum.elim_inr,Finset.smul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => smul_comm ..

theorem counter_first (u v : ℝ) (x y : X) :
    Commute (counter X Y u v) (singleHop x y ⊗ₖ 1) := by
  rw [← first_side]
  apply sub_eq_zero.mp
  have ht := (fields_car X Y).charge (fees u v) (.inl x) (.inl y)
  rw [show fees u v (Sum.inl x : X ⊕ Y) = fees u v (.inl y) from rfl,sub_self,zero_smul] at ht
  exact ht

theorem counter_last (u v : ℝ) (x y : Y) :
    Commute (counter X Y u v) (1 ⊗ₖ singleHop x y) := by
  rw [← last_side]
  apply sub_eq_zero.mp
  have ht := (fields_car X Y).charge (fees u v) (.inr x) (.inr y)
  rw [show fees u v (Sum.inr x : X ⊕ Y) = fees u v (.inr y) from rfl,sub_self,zero_smul] at ht
  exact ht

theorem counter_probes (u v : ℝ) (i : X ⊕ Y) :
    Commute (counter X Y u v) (allProbes X Y i) := by
  cases i
  · exact counter_first ..
  exact counter_last ..

theorem counter_combined (g : Net X E) (f : Net Y R) (U u v : ℝ) :
    Commute (counter X Y u v) (combined g f U) := by
  rw [combined_eq]
  symm
  refine Commute.sub_left (Commute.sub_left ((commSum fun i => (counter_probes u v i).symm).smul_left _)
    (Commute.add_left ?_ ?_)) ((Commute.one_left _).smul_left _)
  · simp only [linksOf,kron_sum_left,smul_kronecker,add_kronecker]
    exact commSum fun _ => ((counter_first ..).symm.add_left (counter_first ..).symm).smul_left _
  simp only [linksOf,kron_sum_right,kronecker_smul,kronecker_add]
  exact commSum fun _ => ((counter_last ..).symm.add_left (counter_last ..).symm).smul_left _


end Virtual

end Exciton
