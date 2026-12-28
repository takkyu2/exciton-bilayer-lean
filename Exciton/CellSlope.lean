module

public import Exciton.PairSlope
public import Exciton.CellGap

/-! The same microscopic lattice can admit motion of pairs on the weak exchange scale. -/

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

variable {D} {ω : ℝ}

theorem Tiling.pair (A : Tiling D t)
    (hw : (D.first : ℝ) < ω * Fintype.card (Point P)) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h : ℝ), |h| ≤ ε →
      ω * Fintype.card (Box P N) ≤ (m : ℝ) →
      (m : ℝ) ≤ (1-ω) * Fintype.card (Box P N) →
      let B := grid (repeatCell P N (weights D t h))
      ∀ n, n ≤ Fintype.card (Box P N) →
        groundEnergy B m U 0 0 - groundEnergy B n U 0 0 ≤ C*h^2*|(n:ℝ)-m| := by
  have : Nonempty T := ⟨D.label 0⟩
  obtain ⟨p,hp⟩ := room D hw
  let d := incidenceBound P
  let γ := thresholdOf D.piece
  let K := maxIsland D.piece
  let b := (4:ℝ)*d
  have hg : 0 < γ := threshold_pos D.piece
  have hb : 0 ≤ b := by unfold b; positivity
  let C := Layout.slopePart p K d γ b 1
  refine ⟨1+|C|,_,by positivity,Layout.weakRadius_pos p K hg hb d,?_⟩
  intro N _ hn m h hh hl hr B n hn'
  have hc := external D N
  have hd := cap D N
  have he := (stack D N).pair_slope hc.all (hc.cap hd) hb
    (hc.scale hd (by intro; simp [loose]))
    (repeat_uniform D.piece Prod.fst (copies D N)) (repeat_size D.piece Prod.fst (copies D N))
    hh (hp N m hl hr) hn' 0
  have hz : (stack D N).twist (0 : Light D N → ℝ) = 0 := by
    ext i
    cases i <;> rfl
  rw [hz,neg_zero,← joint_canonical,← joint_canonical,A.as_energy hn,A.as_energy hn] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show C ≤ 1+|C| by linarith [le_abs_self C])
      (sq_nonneg _)) (abs_nonneg _))


end Tile

end Exciton
