module

public import Exciton.BathSolve
public import Exciton.FlakeStep

/-! Weighted sensitivity of gradient measurements controls the Hessian cost of the shift sum. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {b b' : I → ℝ} {ρ : (I → T) → ℝ} {q : (I → T) → E}
    {U : (I → T) → E → ℝ} {G : (I → T) → E → E}


def reading (q : (I → T) → E) (y : E) (σ : I → T) := dot y (q σ)

def Sensitive (W : E →ₗ[ℝ] E) (b : I → ℝ) (q : (I → T) → E) (u : ℝ) :=
  ∀ y, energy b (osc (reading q y)) ≤ (u * ‖W y‖)^2

omit [Nonempty T] in
theorem penalty_cov (ρ : (I → T) → ℝ) (q : (I → T) → E) (y w : E) :
    dot w (penalty ρ q y) = covar ρ (reading q y) (reading q w) := by
  rw [penalty_test,dot_bias,dot_bias]
  rfl

theorem penalty_dobrushin (hp : Influence ρ R) (hs : Small R b)
    (hb : ∀ i, b i * b' i = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : Sensitive W b q u) (hg : Sensitive M b' q v)
    (hw : ∀ x y, dot x (W y) = dot (W x) y) (hm : ∀ x, M (W x) = x) :
    Expense W (penalty ρ q) 0 (2*u*v) 0 := by
  refine penalty_cost fun y => ?_
  let z := W (penalty ρ q y)
  have hh := hp.cov_bound hs hb (mul_nonneg hu (norm_nonneg _))
    (mul_nonneg hv (norm_nonneg _)) (hf y) (hg (W z))
  rw [← penalty_cov,← hw,hm,show W (penalty ρ q y) = z by rfl,dot_self,abs_of_nonneg
    (sq_nonneg _)] at hh
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    positivity
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hz)
  change ‖z‖ * ‖z‖ ≤ _
  linarith only [hh]

theorem charge_dobrushin (hp : ∀ x, Influence (freq (shiftedU L f q ρ) x) R)
    (hs : Small R b) (hb : ∀ i, b i * b' i = 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : ∀ x, Sensitive W b (fun σ => slopes L g q σ x) u)
    (hg : ∀ x, Sensitive M b' (fun σ => slopes L g q σ x) v)
    (hw : ∀ x y, dot x (W y) = dot (W x) y) (hm : ∀ x, M (W x) = x) :
    ChargeBound W L f g q ρ 0 (2*u*v) 0 :=
  fun x => penalty_dobrushin (hp x) hs hb hu hv (hf x) (hg x) hw hm


end Exciton.Glaze
