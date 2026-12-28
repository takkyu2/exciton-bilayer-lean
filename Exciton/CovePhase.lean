module

public import Exciton.CoveTurns

/-! Scale the integer path to the physical complex insertion. -/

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


variable {u : Point N → ℝ} {q : Faces N} {b₀ : Edges N} {z₀ : Lines N} {b₁ : Point N → ι → ℝ}

def electrode (A : ι → ℝ) (Λ : ℝ) (x y : Point N) := (2*π/Λ) • pairSignal A x y

theorem turn_one (hΛ : 0 < Λ) {k : ℤ} (hk : pairSignal A x y p = Λ*k) :
    phasor (electrode A Λ x y) p = 1 := by
  rw [phasor,volts,electrode,LinearMap.smul_apply,smul_eq_mul,hk,
    show 2*π/Λ*(Λ*k) = (k:ℝ)*(2*π) by field_simp]
  push_cast
  rw [mul_assoc,Complex.exp_int_mul_two_pi_mul_I]

theorem Suite.remote_one (h : Suite A Λ a F c e) (hd : Fintype.card ι = 2)
    (hw : regular N) (hΛ : 0 < Λ) (x y : Point N)
    (σ : Remote c (genAt F) x y → Label) :
    phasor (electrode A Λ x y) (Bath.total (outV A Λ c e x y) σ) = 1 := by
  obtain ⟨k,hk⟩ := h.remote_turns hd hw hΛ x y σ
  exact turn_one hΛ hk

theorem electrode_voltage (hd : Fintype.card ι = 2) (hw : regular N) (ha : Coeff A)
    (hΛ : 0 < Λ) (h₀ : 2*π/Λ ≤ electricRate / 10^59) (x y : Point N) :
    Voltage A x y (scaleRank (distance x y)) (volts (electrode A Λ x y)) electricRate := by
  refine ⟨hd,rank_fits hw (distance_sum x y),ha,rank_upper _,rate_pos.le,le_rfl,fun p => ?_⟩
  rw [volts_norm,electrode,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*π/Λ)]
  exact mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)

theorem electrode_blank (ha : Coeff A) (hl : Patch A X l₀) (hx : x ∉ X)
    (hy : y ∉ X) (Λ : ℝ) (p) (hp : p ∈ l₀) : electrode A Λ x y p = 0 := by
  rw [electrode,LinearMap.smul_apply]
  suffices pairSignal A x y p = 0 by rw [this,smul_zero]
  refine LinearMap.mem_ker.mp (hl.span (LinearMap.ker (pairSignal A x y)) ?_ _ hp)
  intro i hi
  apply LinearMap.mem_ker.mpr
  have hx' : x ≠ i := fun h => hx (h.symm ▸ hi)
  have hy' : y ≠ i := fun h => hy (h.symm ▸ hi)
  rw [starG,pairSignal_grad ha,ite_eq_right hx',ite_eq_right hy',sub_zero]

end Exciton.Boreas.Vortex
