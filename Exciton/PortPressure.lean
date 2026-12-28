module

public import Exciton.PortTwist

/-! Volume-independent comparison for the genuine seam partition in the original orientation of the weak bonds. -/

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

open Layout

def seamZ (S : ι → ℕ) [∀ i, NeZero (S i)] (w : Edge S → ℝ) (m : ℕ)
    (U β : ℝ) (ρ : ι → ℝ) :=
  Exciton.Z (grid w) m U β (seam S (angle S ρ)) (-(seam S (angle S ρ)))

theorem Tiling.direct_pressure (A : Tiling D t) (hw : (D.first:ℝ) < ω * Fintype.card (Point P))
    {x : ℝ} (hx : 0 < x) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (β h : ℝ) (ρ : ι → ℝ), Interior ω (Fintype.card (Box P N)) m →
    β*h^2 = x → |h| ≤ ε →
    let B := stack D N
    let G := (external D N).directGraph
    let α := Embed.group B.label (loose D N)
    ∀ δ ϕ, B.Phases G (loose D N) α (fun e => cellPhase P N ρ e.val) δ ϕ →
    let z := seamZ (fun i => P i * N i) (repeatCell P N (weights D t h)) m U β ρ
    let v := B.spinZ m (B.network G (loose D N) α δ ϕ) x
    0 < v ∧ |(Real.log z + β*B.offset - Real.log v) / Fintype.card (T × Point N)| ≤ C*|h| := by
  have : Nonempty T := ⟨D.label 0⟩
  obtain ⟨p,hp⟩ := room D hw
  let d := incidenceBound P
  let γ := thresholdOf D.piece
  let K := maxIsland D.piece
  let b := 4*(d:ℝ)
  have hg : 0 < γ := threshold_pos D.piece
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨1+|Layout.slope p K x b γ d|,spinRadius p K x b γ d,
    by positivity,spinRadius_pos p K hx hb hg d,?_⟩
  intro N _ hN m β h ρ hm hh hv B G α δ ϕ hd
  have he := B.spin_log (external D N).directs hd (direct_cap D N)
    (repeat_uniform D.piece Prod.fst (copies D N)) hb
    ((external D N).scale (cap D N) (fun _ => by simp [loose]))
    (repeat_size D.piece Prod.fst (copies D N)) (hp N m hm.1 hm.2) hx hh hv
  dsimp only [seamZ]
  rw [A.twisted hN]
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _))⟩

end Tile

end Exciton
