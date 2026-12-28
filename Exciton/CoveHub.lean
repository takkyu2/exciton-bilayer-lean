module

public import Exciton.CoveBranch
public import Exciton.FloeStable

/-! Translate the common source with just the remote sign sum. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

open Saddle
variable {ξ η : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}
    {x₀ y₀ : Point N}

abbrev outV (A : ι → ℝ) (Λ : ℝ) (c : Row F → Point N) (e : Row F → Edges N)
    (x y : Point N) := farMap c (genAt F) x y (shifts A Λ F e)

abbrev outFee (c : Row F → Point N) (x y : Point N) := farMap c (genAt F) x y (fees F)

omit [∀ i, NeZero (N i)] in
theorem cleared_remote (A : ι → ℝ) (Λ : ℝ) (e : Row F → Edges N) (σ : Remote c (genAt F) x₀ y₀ → Label)
    (t : Pinned N ℝ) :
    cleared (Bath.total (outV A Λ c e x₀ y₀) σ + pinnedMap N A Λ t) := by
  intro x
  let D : Wind N →ₗ[ℝ] ℝ :=
    ⟨⟨fun p => col p (sourceSlot ι) x,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  change D (Bath.total (outV A Λ c e x₀ y₀) σ + pinnedMap N A Λ t) = 0
  rw [map_add,Bath.total,map_sum,pinnedMap_apply]
  suffices (∑ i, D (outV A Λ c e x₀ y₀ i (σ i))) = 0 by rw [this,zero_add]; rfl
  refine sum_eq_zero fun i _ => ?_
  rcases σ i with _|(_|_)
  · exact map_zero D
  · rw [outV,farMap,shifts,signed,map_neg]; exact neg_zero
  rfl

def farHub (A : ι → ℝ) (Λ : ℝ) (c : Row F → Point N) (e : Row F → Edges N) (x₀ y₀ : Point N)
    (Φ : ℝ → Wind N → ℝ) (x : ℝ) :=
  log (remoteCenter A Λ c e x₀ y₀ (shell (Φ x)) 0)

namespace Extended
variable (h : Extended Φ φ₀ ψ C)
include h

theorem farTranslated (A : ι → ℝ) (Λ : ℝ) (e : Row F → Edges N)
    (hx : ξ ∈ room) :
    remoteCenter A Λ c e x₀ y₀ (shell (Φ ξ)) 0 =
      exp (C ξ + ‖sourceLine N ξ‖^2/2) * remoteCenter A Λ c e x₀ y₀ (shell ψ) (sourceLine N ξ) := by
  unfold remoteCenter remoteAt central
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm,zero_add]
  congr 1
  rw [anchored,anchored,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hp := cleared_remote A Λ e σ t
  simp only [add_assoc,shell,h.read ξ hx _ hp,norm_sourceLine_add hp,← exp_add]
  congr 1
  ring

theorem farIdentity (d : GaussianDomain A N Λ) (e : Row F → Edges N)
    (hx : ξ ∈ room) :
    farHub A Λ c e x₀ y₀ Φ ξ = C ξ + ‖sourceLine N ξ‖^2/2 +
      logCentral A Λ (outV A Λ c e x₀ y₀) (outFee c x₀ y₀) ψ (sourceLine N ξ) := by
  have hp : 0 < remoteCenter A Λ c e x₀ y₀ (shell ψ) (sourceLine N ξ) := d.central_pos h.tame _
  rw [farHub,h.farTranslated A Λ e hx,log_mul (exp_pos _).ne' hp.ne',log_exp]
  rfl

end Extended


end Exciton.Boreas.Vortex
