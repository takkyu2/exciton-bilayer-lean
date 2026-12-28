module

public import Exciton.BeatProduct

/-! First-order product formula with the free generator distributed evenly over all kinds of events. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Clockwork

open Coupled Desk Filter Topology
variable {E A I : Type} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {k n m : ℕ} {s t : ℝ} {l : List E} {L : List A}

def beat (H : Mat I) (M : E → Mat I) (e : E) (t : ℝ) :=
  (1 + t • M e) * exp (t • ((Fintype.card E:ℝ)⁻¹ • H))

def rotation (H : Mat I) (M : E → Mat I) (l : List E) (t : ℝ) :=
  (l.map (fun e => beat H M e t)).prod

omit [DecidableEq E] in
theorem beat_deriv (H : Mat I) (M : E → Mat I) (e : E) :
    HasDerivAt (beat H M e) (M e + (Fintype.card E:ℝ)⁻¹ • H) 0 := by
  have hx : HasDerivAt (fun t : ℝ => 1 + t • M e) (M e) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (M e)).const_add (1:Mat I)
  have he := hasDerivAt_exp_smul_const ((Fintype.card E:ℝ)⁻¹ • H) (0:ℝ)
  have ht := hx.fun_mul he
  simp only [zero_smul,exp_zero,Matrix.mul_one,add_zero,Matrix.one_mul] at ht
  exact ht

omit [DecidableEq E] in
theorem rotation_zero (H : Mat I) (M : E → Mat I) (l : List E) : rotation H M l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [rotation,List.map_cons,List.prod_cons,← rotation,ih]
    simp [beat]

omit [DecidableEq E] in
theorem rotation_deriv (H : Mat I) (M : E → Mat I) (l : List E) :
    HasDerivAt (rotation H M l)
      (l.map fun i => M i + (Fintype.card E:ℝ)⁻¹ • H).sum 0 := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons e l ih =>
    rw [List.map_cons,List.sum_cons]
    have he := (beat_deriv H M e).fun_mul ih
    rw [rotation_zero,show beat H M e 0 = 1 by simp [beat],Matrix.mul_one,Matrix.one_mul] at he
    exact he

theorem rotate_limit [Nonempty E] [Nonempty I] (H : Mat I) (M : E → Mat I) (hl : Whole l) :
    Tendsto (fun n : ℕ => rotation H M l (dt n) ^ n) atTop (𝓝 (exp (H + ∑ i, M i))) := by
  have he := rotation_deriv H M l
  rw [hl.sum,Finset.sum_add_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_smul,add_comm] at he
  exact product_limit he (rotation_zero H M l)

end Clockwork

end Exciton
