module

public import Exciton.PearlGrowth

/-! Combining the local insertion with a bounded global constraint. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

variable {L₀ : E →ₗ[ℝ] ℝ} {S₀ : Submodule ℝ E}
open Boreas.Vortex

def electricRate : ℝ := 1/1000000
def electricSlack : ℝ := 1/1000

theorem rate_pos : 0 < electricRate := by norm_num [electricRate]

theorem Mean.close (h₀ : Mean φ) (hu : Quiet U) (hv : Quiet V)
    (he : ∀ x, ‖U x - V x‖ ≤ K) : ‖tint φ U - tint φ V‖ ≤ K := by
  rw [← h₀.tint_sub hu hv]
  exact h₀.upper (hu.minus hv) he

variable [FiniteDimensional ℝ E]

theorem Process.join_cost (t₀ : Process W P electricRate f l α 2 n₀)
    (hu : PureTone P U) (ht : SmallFactor W T α electricRate electricSlack)
    (hh : Follows W f h l δ) (ha : 0 ≤ α) (hd : δ ≤ 1) (x : E)
    (hx : ‖(examine l f h x:ℂ)‖ ≤ 2) :
    ‖glint l f (fun z => U z*T z*(h z:ℂ)) x -
      glint l f U x*(examine l f h x:ℂ)‖ ≤ ‖glint l f U x‖/50 := by
  have hv := hu.product ht ha le_rfl
  have he := t₀.local_bound hu ht ha le_rfl (by norm_num [electricRate]) x
  have h₁ := t₀.global_cov hv hh rate_pos.le ha x
  let J := glint l f (fun z => U z*T z) x
  let M := glint l f U x
  have h₂ : ‖J-M‖ ≤ ‖M‖/300 := by
    unfold J M
    unfold electricSlack electricRate at he
    linarith only [he,norm_nonneg (glint l f U x)]
  have h₃ : ‖J‖ ≤ 2*‖M‖ := by linarith only [norm_sub_norm_le J M,h₂,norm_nonneg M]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J*(examine l f h x:ℂ)) _).trans
    ((add_le_add h₁ (show _ ≤ ‖M‖/300*2 from ?_)).trans ?_)
  · rw [← sub_mul,norm_mul]
    exact mul_le_mul h₂ hx (norm_nonneg _) (by positivity)
  · change 1000*electricRate*δ*2*‖J‖ + ‖M‖/300*2 ≤ ‖M‖/50
    unfold electricRate
    linarith only [mul_le_mul_of_nonneg_right hd (norm_nonneg J),h₃,norm_nonneg M]

end Exciton.Glaze
