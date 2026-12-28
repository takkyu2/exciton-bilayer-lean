module

public import Exciton.CellPath
public import Exciton.OneWindow

/-! On the microscopic nearest-neighbour sparse motif the fixed-distance floor survives at every fixed positive exchange time, uniformly in weak hopping and volume. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Spread
variable {ι : Type} [DecidableEq ι] {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {b : ι} {x y : Box P N} {z : Point P}

variable [Fintype ι] {U t h u β ω : ℝ}
variable (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι)

include hu ht hp a in
omit [∀ i, NeZero (P i)] in
theorem free_mobile (z : Point P) (hz : freeSite a z) :
    let D := sparsePlan hu ht (split_origin hp a)
    D.mobile (D.label z) := by
  change (blockAt hu ht (split_origin hp a) (group 0 (tip (0,a)) z)).openBand
  unfold freeSite at hz
  rw [group,dite_eq_left hz]
  change ((univ : Finset Unit)ᶜ).card < (univ : Finset Unit).card
  decide

include hu ht hp a in
theorem free_label (hx : freeSite a (within P N x)) (hy : freeSite a (within P N y)) (hne : x ≠ y) :
    let D := sparsePlan hu ht (split_origin hp a)
    (stack D N).label x ≠ (stack D N).label y := by
  dsimp only
  rw [label,label]
  intro he
  obtain ⟨hh,hc⟩ := Prod.mk.inj he
  change group 0 (tip (0,a)) (within P N x) = group 0 (tip (0,a)) (within P N y) at hh
  unfold freeSite at hx hy
  rw [group,group,dite_eq_left hx,dite_eq_left hy,Option.some.injEq,Subtype.ext_iff] at hh
  exact hne ((coordinates P N).injective (Prod.ext hh hc))

include hu ht a in
theorem sparse_lower (hab : b ≠ a) (hP : ∀ i, 4 ≤ P i)
    (hs : 1 < ω * Fintype.card (Point P)) (hx : 0 < u) (n : ℕ) :
    ∃ B ε : ℝ, ∃ l : ℕ, 0 < B ∧ 0 < ε ∧ ∀ {β h : ℝ}, B ≤ β → β*h^2 = u →
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
      (∀ i, Even (P i * N i)) → l ≤ Fintype.card (Point N) →
    ∀ m : ℕ, Interior ω (Fintype.card (Box P N)) m →
    ∀ x y : Box P N, x ≠ y → freeSite a (within P N x) → freeSite a (within P N y) →
      distance x y ≤ n →
      ε ≤ (G (grid (repeatCell P N (sparse P a t h))) m U β 0 x y).re := by
  have hp (i) : 3 ≤ P i := le_trans (by decide : 3 ≤ 4) (hP i)
  have he : ((sparsePlan hu ht (split_origin hp a)).first:ℝ) < ω * Fintype.card (Point P) := by
    rwa [one,Nat.cast_one]
  obtain ⟨B,ε,l,hB,hε,hh⟩ := (loneTile hu ht hp a).road_lower
    (free_mobile hu ht hp a) he hx (1+6*n+1)
  refine ⟨B,ε,l,hB,hε,?_⟩
  intro β h hβ hh' N _ hn ha hl m hm x y hne hx hy hd
  rw [← lone_weights hu ht hp a]
  exact hh hβ hh' N hn ha hl m hm.1 hm.2 x y (free_label hu ht hp a hx hy hne)
    (road_path hab hP hx hy hd)

end Tile

end Exciton
