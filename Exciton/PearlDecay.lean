module

public import Exciton.PearlComplete
public import Exciton.HailTaylor

/-! Evenness on the second gradient subspace and decay in the full projected background. -/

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

variable {Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}
    {H' : E → E →ₗ[ℝ] E} {A₁ : (E → ℝ) → E → ℝ}
    {W' M' : E →ₗ[ℝ] E} {ζ ξ : ℝ}

variable {I₀ : Type} [Fintype I₀] {Q : I₀ → E} {k : I₀ → ℝ} {f' : E → ℝ}

theorem swept_parity (hl : Frame (l++m)) (hm : ∀ a ∈ m, a ∈ S₀)
    (hp : ∀ y ∈ S₀, pool l r y = shell f' (cap l y)) (hr : ∀ y, r (-y) = r y) :
    ∃ S : Submodule ℝ E, (∀ a ∈ m, a ∈ S) ∧ ∀ y ∈ S, shell f' (-y) = shell f' y := by
  refine ⟨S₀ ⊓ LinearMap.ker (cov l),fun a ha => ⟨hm a ha,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · have := hl.cross ha
    rw [cap_apply] at this
    exact sub_eq_self.mp this
  rintro y ⟨hy,hy'⟩
  have he := pool_flip l hr y
  have hz := LinearMap.mem_ker.mp hy'
  rwa [hp _ (S₀.neg_mem hy),hp _ hy,map_neg,cap_apply,hz,sub_zero] at he

variable [FiniteDimensional ℝ E]

theorem Tray.decay (e : Tray m f' g H D) (hd : D ≤ 1/12000) (hl : Frame (l++m))
    (hm : ∀ a ∈ m, a ∈ S₀) (hp : ∀ y ∈ S₀, pool l r y = shell f' (cap l y))
    (hr : ∀ y, r (-y) = r y) (hx : x ∈ S₀) :
    pool (l++m) r x ≤ Real.exp (-(‖cap (l++m) x‖^2)/3) * pool (l++m) r 0 := by
  have hh {z : E} (hz : z ∈ S₀) := e.blank hl hm hp hz
  obtain ⟨g',H',j,_⟩ := e.frame.column e.jet e.small e.grad
  have ht : dot (cap (l++m) x) (g' 0) = 0 := by
    apply j.still
    intro t
    have hu := pool_flip (l++m) hr (t • x)
    rw [hh (S₀.neg_mem (S₀.smul_mem t hx)),hh (S₀.smul_mem t hx),map_neg,map_smul,shell,shell,
      norm_neg,Real.exp_eq_exp,sub_right_inj] at hu
    exact hu
  have hc := (abs_le.mp (j.cost _ ht)).1
  rw [hh hx,hh S₀.zero_mem,map_zero,shell,shell,← Real.exp_add,Real.exp_le_exp]
  unfold totalCost at hc
  linarith only [hc,mul_le_mul_of_nonneg_right hd (sq_nonneg ‖cap (l++m) x‖),
    sq_nonneg ‖cap (l++m) x‖]

end Exciton.Glaze
