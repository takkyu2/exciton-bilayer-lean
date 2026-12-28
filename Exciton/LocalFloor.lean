module

public import Exciton.Population
public import Exciton.Capture
public import Exciton.Share

/-! An explicit nearest-neighbour lower bound at every finite positive temperature in the canonical ensemble. -/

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

theorem diagonal_control (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hs : Sparse g univ D) (hw : ∀ i, |g.amp i| ≤ a) (ha : 0 ≤ a)
    (hh : 0 < h) (hl : ∀ i, h ≤ g.amp i)
    (hu : 0 < U) (hr : 0 < r) (hb : r ≤ β)
    (he : nextTo g x y) :
    score (heat g m U β 0 0) (vacant m x y) ≤
      localFactor r U a h D * (G g m U β 0 x y).re ^ (1/16:ℝ) := by
  let _ := fixed_nonempty hm
  obtain ⟨e,he⟩ := he
  have s := regular hg hm hs hw ha hu hr hb
  let t := (G g m U β 0 x y).re ^ (1/16:ℝ)
  have hz := (G_real hg hm hu.le (hr.le.trans hb) 0 x y).2
  have ht : 0 ≤ t := Real.rpow_nonneg hz _
  have ht' : t ≤ 1 := Real.rpow_le_one hz
    ((Complex.re_le_norm _).trans (G_le_one g hm U β 0 x y)) (by norm_num)
  have hp : (G g m U β 0 x y).re = t^16 := by
    unfold t
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  have he₀ : 1 ≤ costCap a D := by
    unfold costCap
    linarith [show 0 ≤ 8*(D:ℝ)*a by positivity,sq_nonneg (8*D*a)]
  have he₁ : 8*D*a ≤ costCap a D := by unfold costCap; linarith [sq_nonneg (8*D*a)]
  have he₂ : (8*D*a)^2 ≤ costCap a D := le_add_of_nonneg_left (by positivity)
  have hn := s.caught ((O_bound m x y).mono he₀)
    ((first hs hw ha _ _ x y).mono he₁) ((second hs hw ha _ _ x y).mono he₂)
    (motion_touches g U m x y) (neighborhood_le hs x y) y x ht ht'
      (by rw [physical_score hg,hp])
  change score _ (vacant m x y * _) ≤ _ at hn
  rw [diagonal_motion,score_scale] at hn
  have hw' := (hl e).trans (linkWeight_le (fun j => hh.le.trans (hl j)) he)
  have hz' := s.pos.score_nonneg s.weight (vacant m x y)
  have hL := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hw' 2) hz').trans hn
  rw [physical hg,localFactor,add_mul,one_mul,div_mul_eq_mul_div]
  refine le_add_of_nonneg_of_le ht ?_
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hL

def edgeFloor (p β r a h U : ℝ) (D : ℕ) :=
  ((p / Real.exp (price p β a U D))^2 / localFactor r U a h D)^16

theorem edgeFloor_pos (hp : 0 < p) (hu : 0 < U) (hr : 0 < r) (ha : 0 ≤ a)
    (h β : ℝ) (D : ℕ) : 0 < edgeFloor p β r a h U D := by
  have ht := zero_lt_one.trans_le (localFactor_ge hr hu ha h D)
  unfold edgeFloor; positivity

theorem near (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hs : Sparse g univ D) (hw : ∀ i, |g.amp i| ≤ a) (ha : 0 ≤ a)
    (hh : 0 < h) (hl : ∀ i, h ≤ g.amp i)
    (hu : 0 < U) (hr : 0 < r) (hb : r ≤ β) (hp : 0 < p)
    (hf : (Fintype.card X:ℝ)^2 * p ≤ ((Fintype.card X:ℝ)-m)*m)
    (he : nextTo g x y) :
    edgeFloor p β r a h U D ≤ (G g m U β 0 x y).re := by
  have hy : x ≠ y := (physical_transport hg hm hs hw ha hh hl hu hr hb).distinct he
  have h₁ := (occupation hg hm hs hw ha hu (hr.trans_le hb) hp hy hf).trans
    (diagonal_control hg hm hs hw ha hh hl hu hr hb he)
  have ht := zero_lt_one.trans_le (localFactor_ge hr hu ha h D)
  rw [mul_comm,← div_le_iff₀ ht] at h₁
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 16
  rw [← Real.rpow_mul_natCast (G_real hg hm hu.le (hr.le.trans hb) 0 x y).2] at h₂
  norm_num at h₂
  exact h₂

end Spread

end Exciton
