module

public import Exciton.TakeEdge

/-! Local transport of a physical correlation lower bound. No spectral approximation of the Gibbs state. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
variable {X : Type} [DecidableEq X] [Fintype X] {m : ℕ} {x y z v : X}
open Cold
variable {E : Type} [Fintype E] {g : Net X E} {U β r a b : ℝ} {d : ℕ}

abbrev onsite (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) := fun i : X => O m i i

theorem physical (hg : Proper g) (m : ℕ) (U β : ℝ) :
    heat g m U β 0 0 = state (drift g m U 0) (onsite X m) U β := by
  rw [heat,neg_smul,← smul_neg,generator_eq hg]
  rfl

theorem physical_score (hg : Proper g) (m : ℕ) (U β : ℝ) (x y : X) :
    score (state (drift g m U 0) (onsite X m) U β) (O m x y) =
      (G g m U β 0 x y).re := by
  rw [← physical hg,score,mixed,G,Complex.div_ofReal_re,block_exciton,cross,bar_O]
  rfl

theorem G_symmetric (g : Net X E) (m : ℕ) (U β : ℝ) (x y : X) :
    (G g m U β 0 x y).re = (G g m U β 0 y x).re := by
  have he := score_adj (heat_hermitian g m U β 0 0) (O m y x)
  rw [O_adj,score,score,mixed,mixed,cross,cross,bar_O,bar_O] at he
  rw [G,G,block_exciton,block_exciton,Complex.div_ofReal_re,Complex.div_ofReal_re]
  exact he

def costCap (a : ℝ) (d : ℕ) := 1 + 8*d*a + (8*d*a)^2

theorem regular (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hs : Sparse g univ d) (hw : ∀ i, |g.amp i| ≤ a) (ha : 0 ≤ a)
    (hu : 0 < U) (hr : 0 < r) (hb : r ≤ β) :
    Regular (drift g m U 0) (onsite X m) U β r (costCap a d) := by
  refine ⟨drift_adj ..,fun i => O_adj m i i,fun i => O_bound m i i,numbers m,
    fun i => (first hs hw ha U m i i).mono ?_,?_,hu,hr,hb,?_⟩
  · unfold costCap; nlinarith [sq_nonneg (8 * d * a)]
  · unfold costCap; positivity
  rw [← physical hg]
  exact Z_pos g hm U β _ _

def localFactor (r U a h : ℝ) (d : ℕ) := 1 + moveCost r U (costCap a d) (4*d+2) / h^2

theorem localFactor_ge (hr : 0 < r) (hu : 0 < U) (ha : 0 ≤ a) (h : ℝ) (d : ℕ) :
    1 ≤ localFactor r U a h d := by
  let C := costCap a d
  have h₀ : 0 ≤ C := by unfold C costCap; positivity
  have h₁ := charge_pos hr hu C C
  have h₂ : 0 ≤ oneCost r U C := by unfold oneCost; positivity
  have h₃ : 0 ≤ bracketCost r U C (4*d+2) := by unfold bracketCost; positivity
  unfold localFactor moveCost
  dsimp only
  apply le_add_of_nonneg_right
  change 0 ≤ 2 * (after r U C (bracketCost r U C (4*d+2)) +
    after r U C (after r U C (bracketCost r U C (4*d+2)))) / h^2
  unfold after
  positivity

def nextTo (g : Net X E) (x v : X) :=
  ∃ e, (g.src e = x ∧ g.dst e = v) ∨ (g.dst e = x ∧ g.src e = v)

variable {h : ℝ}

theorem edge_move (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hs : Sparse g univ d) (hw : ∀ i, |g.amp i| ≤ a) (ha : 0 ≤ a)
    (hh : 0 < h) (hl : ∀ i, h ≤ g.amp i)
    (hu : 0 < U) (hr : 0 < r) (hb : r ≤ β)
    (he : nextTo g x v) (hy : v ≠ y) :
    (G g m U β 0 v y).re ≤
      localFactor r U a h d * (G g m U β 0 x y).re ^ (1/16:ℝ) := by
  let _ := fixed_nonempty hm
  obtain ⟨e,he⟩ := he
  have hx : v ≠ x := by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hg e
    exact (hg e).symm
  have h₁ := regular hg hm hs hw ha hu hr hb
  let t := (G g m U β 0 x y).re ^ (1/16:ℝ)
  have hβ := (hr.trans_le hb).le
  have hz := (G_real hg hm hu.le hβ 0 x y).2
  have ht : 0 ≤ t := Real.rpow_nonneg hz _
  have ht' : t ≤ 1 := Real.rpow_le_one hz
    ((Complex.re_le_norm _).trans (G_le_one g hm U β 0 x y)) (by norm_num)
  have hp : (G g m U β 0 x y).re = t^16 := by
    unfold t
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  have he₀ : 1 ≤ costCap a d := by
    unfold costCap
    linarith [show 0 ≤ 8*(d:ℝ)*a by positivity,sq_nonneg (8*d*a)]
  have he₁ : 8*d*a ≤ costCap a d := by unfold costCap; linarith [sq_nonneg (8*d*a)]
  have he₂ : (8*d*a)^2 ≤ costCap a d :=
    le_add_of_nonneg_left (by positivity)
  have hn := h₁.retained ((O_bound m x y).mono he₀)
    ((first hs hw ha _ _ x y).mono he₁) ((second hs hw ha _ _ x y).mono he₂)
    (motion_touches g U m x y) (neighborhood_le hs x y) v ht ht'
      (by rw [physical_score hg,hp])
  change score _ (takePart (O m v v) _) ≤ _ at hn
  rw [take_motion g U m hx hy,score_scale,physical_score hg] at hn
  have hw' := (hl e).trans (linkWeight_le (fun j => hh.le.trans (hl j)) he)
  have hz' := (G_real hg hm hu.le hβ 0 v y).2
  have hL : h^2 * (G g m U β 0 v y).re ≤ moveCost r U (costCap a d) (4*d+2)*t :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hw' 2) hz').trans hn
  rw [localFactor,add_mul,one_mul,div_mul_eq_mul_div]
  refine le_add_of_nonneg_of_le ht ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hL


end Spread

end Exciton
