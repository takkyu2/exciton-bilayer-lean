module

public import Exciton.Metric
public import Exciton.LocalFloor
public import Exciton.Pattern

/-! Strict correlations uniformly over all volumes, for any fixed nonzero separation and densities bounded away from the endpoints. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak Cold
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] {m : ℕ}
    {g : Net X E} {U β r h a p : ℝ} {D : ℕ} {x y u v : X}

def distanceFloor (p β r a h U : ℝ) (D k : ℕ) :=
  (edgeFloor p β r a h U D / (localFactor r U a h D)^2)^(16^k)

theorem distanceFloor_pos (hp : 0 < p) (hu : 0 < U) (hr : 0 < r) (ha : 0 ≤ a)
    (h β : ℝ) (D k : ℕ) : 0 < distanceFloor p β r a h U D k := by
  have ht := zero_lt_one.trans_le (localFactor_ge hr hu ha h D)
  have hf := edgeFloor_pos hp hu hr ha h β D
  unfold distanceFloor; positivity

theorem along_floor (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hs : Sparse g univ D) (hw : ∀ i, |g.amp i| ≤ a) (ha : 0 ≤ a)
    (hh : 0 < h) (hl : ∀ i, h ≤ g.amp i)
    (hu : 0 < U) (hr : 0 < r) (hb : r ≤ β) (hp : 0 < p)
    (hf : (Fintype.card X:ℝ)^2 * p ≤ ((Fintype.card X:ℝ)-m)*m)
    {k : ℕ} (he : Walk g k x y) (hn : x ≠ y) :
    distanceFloor p β r a h U D k ≤ (G g m U β 0 x y).re := by
  have ht := physical_transport hg hm hs hw ha hh hl hu hr hb
  let L := localFactor r U a h D
  have hL : 1 ≤ L := localFactor_ge hr hu ha h D
  have hl₀ := edgeFloor_pos hp hu hr ha h β D
  cases he.rev with
  | stay => exact (hn rfl).elim
  | @step j _ v _ hv hw' =>
    have hu' := near hg hm hs hw ha hh hl hu hr hb hp hf hv.rev
    have hh' := ht.along (ht.distinct hv.rev) (hw'.rev.mono (Nat.le_succ j))
    refine le_trans (pow_le_pow_left₀ (div_nonneg hl₀.le (sq_nonneg L))
      (div_le_div_of_nonneg_right hu' (sq_nonneg L)) _) (hh'.trans ?_)
    exact div_le_self (G_real hg hm hu.le (hr.le.trans hb) 0 _ _).2 (one_le_pow₀ hL)

open Torus

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → ℕ}
    [∀ i, NeZero (S i)] {w : Edge S → ℝ}

theorem finite_distance (hS : ∀ i, 3 ≤ S i) (hm : m ≤ Fintype.card (Point S))
    (hw : TwoValues w a h) (hu : 0 < U) (hb : 0 < β) (hp : 0 < p)
    (hf : (Fintype.card (Point S):ℝ)^2 * p ≤ ((Fintype.card (Point S):ℝ)-m)*m)
    {x y : Point S} (hn : x ≠ y) :
    distanceFloor p β β a h U (2*Fintype.card ι) (distance x y) ≤ (G (grid w) m U β 0 x y).re := by
  have hl (e) : h ≤ w e := (hw.both e).elim (fun he => hw.2.1.le.trans_eq he.symm) (fun he => he.ge)
  exact along_floor (proper hS _) hm (atEnds_grid w univ) hw.le
    (hw.1.le.trans hw.2.1.le) hw.1 hl hu hb le_rfl hp hf (shortest w x y) hn


end Spread

end Exciton
