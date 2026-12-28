module

public import Exciton.FlintBoard

/-! The register heat at fixed real field is invariant under a separate rotation per cell. -/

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

theorem law_fixed {X E : Type} [DecidableEq X] [Fintype X] [Fintype E]
    {g : Net X E} {L : Finset X} (h : Connected g U) {m : ℕ} (hn : m+Lᶜ.card = L.card)
    (C : Matrix X X ℂ) (δ p : ℝ) :
    roll Coupled.level ((2*p:ℝ):ℂ) ((law h h L L C δ).submatrix (labels hn) (labels hn)) =
      (law h h L L C δ).submatrix (labels hn) (labels hn) := by
  ext i j
  let e := labels hn
  have hl := Tide.level_diff hn (e i) (e j)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hl
  have hk : Coupled.phase ((2*p:ℝ):ℂ) (Coupled.level j - Coupled.level i:ℤ) =
      Virtual.phase (2*p*((e j).1.val-(e i).1.val:ℝ)+2*p*((e j).2.val-(e i).2.val:ℝ)) := by
    rw [hl,Coupled.phase,Virtual.phase]
    push_cast
    congr 2
    ring
  rw [roll_apply,hk,mul_comm]
  have hh := law_step h h L L C δ p p (e i) (e j)
  simp only [sub_self,phase_zero,phasedLaw,inv_one,one_pow,zero_smul,add_zero] at hh
  exact hh

omit [∀ (i : Axis d), NeZero (N i)] in
theorem heat (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (t F : ℝ) (i : BlockId s r N) :
    rotate (charges a i) (drivenHeat h hu hw t F i) = drivenHeat h hu hw t F i := by
  rcases i with o|⟨o,j⟩
  · change rotate (charges a (spineId s r o)) (drivenHeat h hu hw t F (spineId s r o)) =
      drivenHeat h hu hw t F (spineId s r o)
    rw [spine,drivenHeat,tree_driver]
    have hm (n : ℕ) : roll Coupled.level ((2*a o:ℝ):ℂ) (mag n) = mag n := by
      apply Helix.fixed
      intro i j he
      by_cases h : i = j
      · rw [h]
      simp [mag_entry,h] at he
    simp only [program,driven,map_add,← Complex.coe_smul,map_smul,hm,law_fixed]
  change rotate (charges a (bankId o j)) (driver h hu hw t (t*F:ℝ) (bankId o j)) = _
  rw [tray_driver,map_add,Desk.field,Flint.diag]
  have hc : Conserves Reservoir.ordinate (Reservoir.generator (beginAt j) (endAt j) t) := by
    apply Conserves.smul
    apply Conserves.sum
    intro e p q hp
    rw [Reservoir.ordinate,Reservoir.ordinate,Reservoir.link_comm (beginAt j e) (endAt j e) p q hp]
  rw [steady _ (A:=Reservoir.generator (beginAt j) (endAt j) t) (fun p q h => by
    simp only [charges,bankId,loadAt,hc p q h])]
  exact (tray_driver h hu hw o t (t*F:ℝ) j).symm

end Rime

end Atlas
end Exciton
