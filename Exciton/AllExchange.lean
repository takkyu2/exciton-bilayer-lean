module

public import Exciton.AllBoth
public import Exciton.ExchangeUpper
public import Exciton.CellGap
public import Exciton.CellSlope

/-! The energy, warm and uniform rigidity windows have a single microscopic input. -/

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


def EnergyWindow {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, NeZero (P i)] (V : ℝ → Edge P → ℝ) (U ω : ℝ) : Prop :=
  ∃ ν C ε : ℝ, 0 < ν ∧ 0 < C ∧ 0 < ε ∧
  ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
  ∀ h : ℝ, |h| ≤ ε →
    let B := grid (repeatCell P N (V h))
    let D := Fintype.card (Box P N)
    ∃ hH : ∀ n k, (jointH B n k U).IsHermitian,
      let E := fun n k => sInf (Set.range (hH n k).eigenvalues)
      ∀ m, Interior ω D m →
        (∀ n r, n ≤ D → r ≤ D → OneParticle m n r →
          ν ≤ E n r - E m m - U/2*((n:ℝ)-r)) ∧
        (∀ n, n ≤ D → E m m - E n n ≤ C*h^2*|(n:ℝ)-m|) ∧
        (∀ n, Interior ω D n → |E m m - E n n| ≤ C*h^2*|(n:ℝ)-m|) ∧
        ∀ n r, Interior ω D n → r ≤ D →
          ν*|(n:ℝ)-r| - C*h^2*|(n:ℝ)-m| ≤ E n r - E m m - U/2*((n:ℝ)-r)

def WarmBounds {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, NeZero (P i)] (V : ℝ → Edge P → ℝ) (U ω : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ n₀ : ℕ,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), Interior ω (Fintype.card (Box P N)) m →
      |h| ≤ ε → 0 ≤ β → β*h^2 ≤ ε →
      let w := repeatCell P N (V h)
      (∀ x y, ‖G (grid w) m U β 0 x y‖ ≤ 27 / 2 ^ distance (cell P N x) (cell P N y)) ∧
      (0 < β → ∀ n ≥ n₀, (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) →
        ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
          |stiffness w m U β r s| ≤ (3/4:ℝ)^n)

def ExchangeWindow {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, NeZero (P i)] (V : ℝ → Edge P → ℝ) (U ω : ℝ) : Prop :=
  EnergyWindow P V U ω ∧ WarmBounds P V U ω ∧ BothBounds P V U ω ∧
  (Fintype.card ι = 2 →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), Interior ω (Fintype.card (Box P N)) m → |h| ≤ ε → 0 ≤ β →
    ∀ x y, ‖G (grid (repeatCell P N (V h))) m U β 0 x y‖ ≤
      (1+(distance (cell P N x) (cell P N y):ℝ)) ^ (-(1 / (128 * (1+C*(1+β*h^2))))))

theorem Tiling.exchange_window (A : Tiling D t) (hU : 0 < U) (ht : 0 < t) (hw : 0 < ω)
    (hu : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ExchangeWindow P (weights D t) U ω := by
  refine ⟨?_,A.high_window hw hu,A.both_bounds hU ht hw hu,fun hi => A.power_cost hi hw hu⟩
  obtain ⟨ν,ε,hν,hε,hg⟩ := A.gap hu
  obtain ⟨C,δ,hC,hδ,hs⟩ := A.pair hu
  refine ⟨ν,C,min ε δ,hν,hC,lt_min hε hδ,?_⟩
  intro N _ hn h hh B V
  refine ⟨fun n k => joint_hermitian B n k U,?_⟩
  intro E m hm
  have go := hg N hn m h (le_of_le_min_left hh) hm.1 hm.2
  have shift := hs N hn m h (le_of_le_min_right hh) hm.1 hm.2
  refine ⟨go.2.1,shift,?_,?_⟩
  · intro n hx
    have ht' := hs N hn n h (le_of_le_min_right hh) hx.1 hx.2 m (hm.fits hw)
    rw [abs_sub_comm] at ht'
    exact abs_sub_le_iff.mpr ⟨shift n (hx.fits hw),ht'⟩
  intro n r hx hr
  have ht' := (hg N hn n h (le_of_le_min_left hh) hx.1 hx.2).1 n r (hx.fits hw) hr
  rw [sub_self,abs_zero,zero_add,abs_sub_comm (r:ℝ)] at ht'
  change _ ≤ centeredCost B m n r U
  unfold centeredCost at ht' ⊢
  dsimp [B]
  linarith only [shift n (hx.fits hw),ht']

end Tile

end Exciton
