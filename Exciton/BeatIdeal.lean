module

public import Exciton.BeatRead
public import Exciton.CensusNormal

/-! The free-clock product converges to the exponential of the sum of the scalar events. -/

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


open Census

variable (c : E → ℂ) (a : I → E → ℂ)

def ideal (e : E) := c e * ∏ i, a i e

def clean (n : ℕ) :=
  freeClocks (factorAt c n) (fun i p => a i p.2) univ

omit [DecidableEq E] in
theorem clean_power (n : ℕ) :
    clean c a n = ∏ e, (1+(dt n:ℂ)*ideal c a e)^n := by
  rw [clean,freeClocks,Fintype.prod_prod_type,Finset.prod_comm]
  simp only [factorAt,pulse,compl_empty,prod_const,card_univ,Fintype.card_fin,ideal,mul_assoc]

theorem continuous_clock (z : ℂ) :
    Tendsto (fun n => (1+(dt n:ℂ)*z)^n) atTop (𝓝 (Complex.exp z)) := by
  have hd : HasDerivAt (fun t : ℝ => (1:ℂ)+t*z) z 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const z).const_add 1
  simpa only [Complex.exp_eq_exp_ℂ] using product_limit hd (by simp)

theorem clean_limit :
    Tendsto (clean c a) atTop (𝓝 (Complex.exp (∑ e, ideal c a e))) := by
  simp_rw [show clean c a = (fun n => ∏ e, (1+(dt n:ℂ)*ideal c a e)^n) from funext (clean_power c a),
    Complex.exp_sum]
  generalize (univ : Finset E) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (continuous_clock (ideal c a i)).mul ih

end Clockwork

end Exciton
