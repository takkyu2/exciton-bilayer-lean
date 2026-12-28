module

public import Exciton.CalmArc

/-! Energy per cell with an explicit mesh-independent entropy term and angular error. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

variable {B T : ℕ} [NeZero B] [NeZero T] {H : ℝ}

theorem log_card (B T : ℕ) [NeZero T] (X : Type) [DecidableEq X] [Fintype X] :
    (Fintype.card (X → Fin (B*T)) : ℝ) *
      Real.exp (-(Fintype.card X * Real.log (T:ℝ))) =
      (Fintype.card (X → Fin B) : ℝ) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast NeZero.pos T
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,mul_pow,Real.exp_neg,← Real.log_pow,
    Real.exp_log (pow_pos ht _),mul_assoc,mul_inv_cancel₀ (pow_pos ht _).ne',mul_one]

omit [∀ i, NeZero (P i)] in
theorem NearCosine.energy (hw : NearCosine P K 0 ε W) (hK : ∀ i, 0 ≤ K i)
    (hH : ∑ i, K i ≤ H) (B T : ℕ) [NeZero B] [NeZero T] :
    angularMean (B*T) W (spinCost P K 0) ≤
      Fintype.card (Point N) * (ε + H * (2*Real.pi/T)^2 + Real.log T) := by
  let e := spinCost (N:=N) P K 0
  let n := (Fintype.card (Point N) : ℝ)
  have ha (i : Point N → Fin (B*T)) (j : Point N → Fin B) :
      Real.log (W (gridAngle (B*T) i)) + e (gridAngle (B*T) i) -
        Real.log (W (gridAngle (B*T) (arcEntry T j))) ≤ n * (ε + H * (2*Real.pi/T)^2) := by
    have hh := change_sites (fun θ => Real.log (W θ) + e θ) hw.2
      (gridAngle (B*T) (arcEntry T j)) (gridAngle (B*T) i)
    have hl := small_arc_cost P T hK hH j
    dsimp only [n,e] at *
    linarith
  rw [mul_add]
  exact finite_trial (fun i => W (gridAngle (B*T) i)) (fun i => e (gridAngle (B*T) i))
    (arcEntry T) (arc_injective T) (fun i => hw.1 _) _ _ ha (log_card B T (Point N))

end Torus

end Exciton
