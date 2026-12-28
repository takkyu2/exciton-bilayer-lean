module

public import Exciton.HarborBranch

/-! Add a constant to the real insertion to sum the physical edges with nonnegative weights. -/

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

variable {z₁ z₂ : Wind N} {U₀ V₀ : Wind N → ℂ} {F₁ F₂ : ℕ → Finset (Point N)}
    {Z₁ : Set (Point N × ℕ)} {S : Finset (Point N)} {l₁ : List (Wind N)}
    {I : Type} [Fintype I] {Q : I → Wind N} {k₀ : I → ℝ}
    {G₁ : Wind N → Wind N} {H₁ : Wind N → Wind N →ₗ[ℝ] Wind N}

variable {u v : Point N → ℝ} {Q₀ : ι → Arc}
    {g₀ : (Edge N → ℝ) → ℝ} {U₁ V₁ : (Edge N → ℝ) → ℂ}
    {r₁ r₂ : Edge N → ℝ}

open Torus.Trails
variable {Q₁ : ι → Arc} {b₀ : Edges N} {z₀ : Lines N} {b₁ : Point N → ι → ℝ}
    {v₀ : Raw N} {k₁ : ι → ℤ}

variable {G : ℂ → (Point N → ℝ) → ℝ} {H : (Edge N → ℝ) → ℝ}
    {χ : (Point N → ℝ) → ℂ} {ξ η : ℝ} {K₀ : Edge N → Edge N → ℝ} {Z : Wind N → ℂ}
    {d₀ : ℝ} {b : Knots.Basin (spread G) K₀ (sizeR N) d₀}

variable {K : ι → ℝ} {M : List (Packet N)} {φ₀ : Wind N → ℝ}
    {Φ : ℝ → Wind N → ℝ} {C₀ : ℝ → ℝ}

structure SmallCharge (f : Wind N → ℝ) : Prop where
  cont : Continuous f
  bound : ∀ p, |f p| ≤ 4

theorem Carried.small (h : Carried Q₁ χ Z) (A : ι → ℝ) (Λ : ℝ) (x y : Point N) :
    SmallCharge (phaseRead A Λ x y Z) := by
  have he : Continuous (phasor (electrode A Λ x y)) := by
    have := (electrode A Λ x y).continuous_of_finiteDimensional
    unfold phasor volts
    fun_prop
  refine ⟨Complex.continuous_re.comp (he.mul h.cont),fun p =>
    (Complex.abs_re_le_norm _).trans ?_⟩
  rw [norm_mul,phasor_norm,one_mul]
  exact h.bound _

def funded (φ f : Wind N → ℝ) (p : Wind N) := φ p - log (8+f p)

namespace SmallCharge
variable (h : SmallCharge f)
include h

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem tame : Tame f := ⟨h.cont,4,h.bound⟩

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem pos (p : Wind N) : 0 < 8+f p := by linarith only [(abs_le.mp (h.bound p)).1]

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem continuous (hφ : Continuous φ) : Continuous (funded φ f) :=
  hφ.sub ((continuous_const.add h.cont).log fun p => (h.pos p).ne')

theorem shell_eq (φ : Wind N → ℝ) (p) :
    shell (funded φ f) p = (8+f p)*shell φ p := by
  rw [shell,shell,funded,sub_sub_eq_add_sub,add_sub_right_comm,exp_add,exp_log (h.pos _),mul_comm]

theorem split (d : GaussianDomain A N Λ) (hφ : Tame φ) (p : Wind N) :
    anchored A Λ (shell (funded φ f)) p =
      anchored A Λ (observed φ f) p + 8*anchored A Λ (shell φ) p := by
  rw [anchored,anchored,anchored,← integral_const_mul,← integral_add
    (d.integrable (hφ.mark h.tame) p) ((d.integrable hφ.envelope p).const_mul 8)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [h.shell_eq,observed]
  ring

theorem orbit (d : GaussianDomain A N Λ) (hφ : Tame φ) :
    orbitTest A Λ (observed φ f) 0 =
      fun v => orbitTest A Λ (shell (funded φ f)) 0 v - 8*orbitTest A Λ (shell φ) 0 v := by
  funext v
  by_cases hv : legal v.1
  · simp only [orbitTest,hv,ite_true,orbital,h.split d hφ]
    rw [(d.wound (hφ.mark h.tame) _ _).tsum_add ((d.wound hφ.envelope _ _).mul_left 8),
      tsum_mul_left,add_sub_cancel_right]
  simp [orbitTest,hv]

end SmallCharge

end Exciton.Boreas.Vortex
