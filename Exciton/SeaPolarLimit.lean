module

public import Exciton.SeaPolar

/-! The saturated polarization differs from the local weight by at most a constant times U. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


open Embed
variable {c ε : ℝ} {u : Magnet.Band L}

theorem linear_leak (h : Connected g U) (hs : Alternating g L) (hr : Minimal g L)
    (hx : Lᶜ.card ≤ L.card) (x : X) (hc : 0 < c) (hd : 0 < r) (he : ExpansionAt g a c r U) :
    ‖polarization (h.vec (card_le_univ L)) x - weightAt g x‖ ≤
      2 * ‖longitudinal x - weightAt g x • (1:Mat (Fock X))‖ * Real.sqrt (c/r) * U := by
  have ht := spill (both_cut g) (rank_cut (frame_unit h L) (north hx))
    (rank_norm (frame_unit h L) (north hx)) (col_kill h hs (north hx)) hd hc he.off
  apply le_trans (polar_spill h hs hr hx x)
  rw [mul_assoc (2*_) _ U]
  have hu := h.repels
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  exact ht

theorem polar_limit (hg : Proper g) (hs : Alternating g L) (hr : Minimal g L)
    (hx : Lᶜ.card ≤ L.card) (x : X) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, U ≤ δ → ∀ h : Connected g U,
      ‖polarization (h.vec (card_le_univ L)) x - weightAt g x‖ ≤ ε := by
  obtain ⟨u,hu,hw⟩ := minWeight_exists g
  obtain ⟨d,c,r,hd,hc,hr',he⟩ := expansion hg hs hu hw
  let B := 2 * ‖longitudinal x - weightAt g x • (1:Mat (Fock X))‖ * Real.sqrt (c/r)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨min d (ε/(1+B)),by positivity,fun U hU h => ?_⟩
  obtain ⟨hd',hu'⟩ := le_min_iff.mp hU
  apply le_trans (linear_leak h hs hr hx x hc hr' (he U h.repels.le hd'))
  change B * U ≤ ε
  have hv := (le_div_iff₀ (by positivity : 0 < 1+B)).mp hu'
  linarith [h.repels]

end Fermi

end Exciton
