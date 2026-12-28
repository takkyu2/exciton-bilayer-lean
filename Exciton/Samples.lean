module

public import Exciton.Routes
public import Exciton.Share

/-! From one good pair per pair of distinct cells to arbitrary physical observables. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Torus Cold Weak
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] {w : Bond P N → ℝ}
    {m : ℕ} {U β r a h b η : ℝ}

def moves (P : ι → ℕ) := 5 * ∑ i, P i

theorem sample (i : ι) (hN : ∀ i, 3 ≤ N i) (F : Box P N → Box P N → ℝ)
    (seed : ∀ z t : Point N, z ≠ t → ∃ u v, cell P N u = z ∧ cell P N v = t ∧
      b / (1+(distance z t:ℝ))^η ≤ F u v)
    (w : Bond P N → ℝ) (x y : Box P N) :
    ∃ u v, u ≠ v ∧ Walk (grid w) (2 * ∑ j, P j) x u ∧
      Walk (grid w) (3 * ∑ j, P j) y v ∧
      ∃ l : ℕ, l ≤ distance (cell P N x) (cell P N y) + 1 ∧ b / (1+(l:ℝ))^η ≤ F u v := by
  have hh (z t : Point N) (h : z ≠ t) (hz : cell P N x = z)
      (ht : cell P N y = t ∨ tip (cell P N y,i) = t)
      (hd : distance z t ≤ distance (cell P N x) (cell P N y) + 1) :
      ∃ u v, u ≠ v ∧ Walk (grid w) (2 * ∑ j, P j) x u ∧
        Walk (grid w) (3 * ∑ j, P j) y v ∧
        ∃ l : ℕ, l ≤ distance (cell P N x) (cell P N y) + 1 ∧ b / (1+(l:ℝ))^η ≤ F u v := by
    obtain ⟨u,v,hu,hv,hf⟩ := seed z t h
    refine ⟨u,v,fun he => h (hu.symm.trans ((congrArg (cell P N) he).trans hv)),
      inside w (hz.trans hu.symm),?_,_,hd,hf⟩
    rcases ht with ht|ht
    · exact (inside w (ht.trans hv.symm)).mono (by omega)
    exact beyond w i (ht.trans hv.symm)
  by_cases he : cell P N x = cell P N y
  · have ht : cell P N y ≠ tip (cell P N y,i) := (proper hN (fun _ => 0) (cell P N y,i)).symm
    exact hh _ _ (fun e => ht (he.symm.trans e)) rfl (Or.inr rfl) (distance_step _ _ _).1
  exact hh _ _ he rfl (Or.inl rfl) (by omega)


theorem propagate (i : ι) (hN : ∀ i, 3 ≤ N i) (hm : m ≤ Fintype.card (Box P N))
    (hw : ∀ e, |w e| ≤ a) (ha : 0 ≤ a) (hh : 0 < h) (hl : ∀ e, h ≤ w e)
    (hu : 0 < U) (hr : 0 < r) (hb : r ≤ β) (hb' : 0 ≤ b) (hη : 0 ≤ η)
    (seed : ∀ z t : Point N, z ≠ t → ∃ u v, cell P N u = z ∧ cell P N v = t ∧
      b / (1+(distance z t:ℝ))^η ≤ (G (grid w) m U β 0 u v).re)
    (x y : Box P N) :
    let L := localFactor r U a h (2 * Fintype.card ι)
    let k : ℕ := 16 ^ moves P
    (b/L^2)^k / (2+(distance (cell P N x) (cell P N y):ℝ))^(η*k) ≤
      (G (grid w) m U β 0 x y).re := by
  let L := localFactor r U a h (2 * Fintype.card ι)
  let k : ℕ := 16 ^ moves P
  let F (x y : Box P N) := (G (grid w) m U β 0 x y).re
  let l := distance (cell P N x) (cell P N y)
  have hg : Proper (grid w) := proper (fun j => (hN j).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (P j)))) w
  have ht := physical_transport hg hm (atEnds_grid w univ) hw ha hh hl hu hr hb
  obtain ⟨u,v,hne,tx,ty,j,hj,hj'⟩ := sample i hN F seed w x y
  have he := ht.pair hne tx ty
  rw [show (2 * ∑ i, P i) + (3 * ∑ i, P i) = moves P by unfold moves; omega] at he
  have hL : 1 ≤ L := localFactor_ge hr hu ha _ _
  have hL' : 1 ≤ L^2 := one_le_pow₀ hL
  have hn : 0 ≤ F x y := (G_real hg hm hu.le (hr.le.trans hb) 0 _ _).2
  have hd : 1 + (j:ℝ) ≤ 2 + (l:ℝ) := by
    have hj₀ : (j:ℝ) ≤ l + (1:ℝ) := by exact_mod_cast hj
    linarith
  have hlow := (div_le_div_of_nonneg_left hb' (by positivity) (Real.rpow_le_rpow
    (by positivity) hd hη)).trans hj'
  change (b/L^2)^k / (2+(l:ℝ))^(η*k) ≤ F x y
  rw [Real.rpow_mul_natCast (by positivity)]
  rw [← div_pow,div_right_comm]
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hlow (sq_nonneg L)) k) (he.trans ?_)
  exact div_le_self hn hL'

end Spread

end Exciton
