module

public import Exciton.PearlBlend

/-! Pull a phase through a sweep of gradients and a sum of shifts preserving that phase. -/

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

theorem pool_fiber (hl : ∀ a ∈ l, L₀ a = 0)
    (he : ∀ y, L₀ y = L₀ x → f y = f' y) : pool l f x = pool l f' x := by
  induction l generalizing f f' with
  | nil => exact he x rfl
  | cons a l ih =>
    rw [pool,pool]
    apply ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    intro z hz
    apply integral_congr_ae
    exact Eventually.of_forall fun t => he _ (by rw [map_add,hz,map_smul,
      hl a List.mem_cons_self,smul_zero,add_zero])

theorem phasor_add (L₀ : E →ₗ[ℝ] ℝ) (x y : E) :
    phasor L₀ (x+y) = phasor L₀ x * phasor L₀ y := by
  rw [phasor,volts,map_add,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem phase_fix (hl : ∀ a ∈ l, L₀ a = 0) (x : E) : phasor L₀ (cap l x) = phasor L₀ x := by
  have he : L₀ (cov l x) = 0 :=
    LinearMap.mem_ker.mp (cov_in (M:=LinearMap.ker L₀)
      (fun a ha => LinearMap.mem_ker.mpr (hl a ha)) x)
  rw [phasor,volts,cap_apply,map_sub,he,sub_zero]; rfl

theorem phase_pass (hl : ∀ a ∈ l, L₀ a = 0) (hq : ∀ i, phasor L₀ (Q i) = 1)
    (h₀ : ∀ x, Mean (fun r => A₁ r x))
    (hp : ∀ r, Quiet r → ∀ x ∈ S₀,
      pool l (addFields Q k (observed f r)) x = observed f' (A₁ r) (cap l x))
    (hv : Quiet V) (hx : x ∈ S₀) :
    pool l (addFields Q k (observed f (fun z => (phasor L₀ z * V z).re))) x =
      observed f' (fun z => (phasor L₀ z * dye A₁ V z).re) (cap l x) := by
  have hw := hp _ ((Quiet.solid (phasor L₀ x)).product hv).real x hx
  refine (pool_fiber hl ?_).trans (hw.trans ?_)
  · intro y hy
    refine sum_congr rfl fun i _ => ?_
    rw [observed,phasor_add,hq,mul_one,show phasor L₀ y = phasor L₀ x by rw [phasor,volts,hy]; rfl]
    rfl
  rw [observed,observed,phase_fix hl,dye,← (h₀ _).tint_mul _ hv]
  rfl

end Exciton.Glaze
