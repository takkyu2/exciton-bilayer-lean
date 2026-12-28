module

public import Exciton.PullOpposite
public import Exciton.CellBudget
public import Exciton.CommonGround

/-! Upper bounds on counterflow stiffness at low and zero temperature. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)


open Filter Topology Layout
variable {D} {ω : ℝ}

theorem Tiling.rigidity (A : Tiling D t) (hU : 0 < U) (ht : 0 < t) (hw : 0 < ω)
    (hu : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ∃ ε W C : ℝ, 0 < ε ∧ 0 < W ∧ 0 ≤ C ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h : ℝ), Interior ω (Fintype.card (Box P N)) m → 0 < h → h ≤ ε →
    ∀ r : ι → ℝ, (∀ i, |r i| ≤ 1) →
      let w := repeatCell P N (weights D t h)
      (∀ β ≥ W, stiffness w m U β r (-r) ≤ C * (1/β + h^2)) ∧
      regularTwist w m U r (-r) ∧ groundStiffness w m U r (-r) ≤ C * h^2 := by
  have : Nonempty T := ⟨D.label 0⟩
  obtain ⟨p,K,d,γ,b,W,ε,hW,hε,hq⟩ := can_vary D hu
  let L := ceiling p K d γ b
  let C := 2 * L * rampLimit P
  have hL : 0 < L := ceiling_pos ..
  refine ⟨ε,W,C,hε,hW,by unfold C rampLimit; positivity,?_⟩
  intro N _ hn m h hm hh hh' r hr w
  have hS (i) : 3 ≤ P i * N i := (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  have hp (e) : 0 < w e := by
    unfold w repeatCell weights
    split <;> assumption
  have hl := EdgeLimit.torus_limit hS hp (hm.fits hw) hU r (-r)
  have hf (β : ℝ) (hb : W ≤ β) : stiffness w m U β r (-r) ≤ C * (1/β + h^2) := by
    have q := hq N m h β ((abs_of_pos hh).le.trans hh') hb hm
    have hv : 0 < (Fintype.card (Box P N):ℝ) := by positivity
    have hb' := hW.trans_le hb
    rw [A.pull_opposite hn]
    apply (div_le_div_of_nonneg_right (q.curvature_upper (fun e => cellPhase P N r e.val)) hv.le).trans
    have hc := mul_le_mul_of_nonneg_left (cellPhase_sq (N:=N) D r hr)
      (show 0 ≤ L * (1+β*h^2) from by positivity)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hc hb'.le) (by norm_num : (0:ℝ) ≤ 2)) hv.le).trans ?_
    unfold C
    exact le_of_eq (by field_simp)
  refine ⟨hf,hl.1,?_⟩
  have he : Tendsto (fun β : ℝ => C * (1/β+h^2)) atTop (𝓝 (C*h^2)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_id
      |>.add_const (h^2) |>.const_mul C)
  exact le_of_tendsto_of_tendsto hl.2 he ((eventually_ge_atTop W).mono hf)


end Tile

end Exciton
