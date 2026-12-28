module

public import Exciton.ArcWindow
public import Exciton.ReadSign

/-! A volume-uniform conversion of Gaussian and tail estimates to the true number-restricted angular traces. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion Glide
variable {θ : Point N → ℂ} {L n₀ m₀ : ℕ}
    {C : Point N → Option Letter} {β τ₀ a W T c γ : ℝ} {D₀ b₀ z : ℂ}

theorem window_compare (hn : Fintype.card (Sites s r N) < n₀) (hW : 1 ≤ W)
    (hr : ∀ o, (θ o).im = 0) (hD : 0 < D₀)
    (hs : 128*(1+Real.pi*W) ≤ γ*Fintype.card (Point N))
    (hf : ∀ j : Fin n₀, Shape
      (windowed h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W z D₀ j) (Fintype.card (Point N)) γ W)
    (h₀ : ∀ j : Fin n₀, 0 < windowed h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W z D₀ j 0) :
    0 < microSector h hu hw ρ β τ₀ κ m₀ θ (noneAt N) ∧
    ∀ (C : Point N → Option Letter) (b : ℂ),
      (∀ j : Fin n₀, Close
        (windowed h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W z D₀ j)
        (windowed h hu hw ρ β τ₀ κ m₀ θ C W z (b*D₀) j) (Fintype.card (Point N)) γ W) →
      ‖microSector h hu hw ρ β τ₀ κ m₀ θ C /
        microSector h hu hw ρ β τ₀ κ m₀ θ (noneAt N) / b - 1‖ ≤ 8212*γ := by
  have hp : 0 < n₀ := by omega
  let : NeZero n₀ := ⟨hp.ne'⟩
  have hb := breadth_positive hW
  obtain ⟨h₁,h₂⟩ := arc_compare hf h₀ hs
  rw [window_extract h hu hw ρ hn hW,mul_assoc] at h₁
  have hi := micro_real h hu hw ρ β τ₀ κ m₀ hr
  have hq := sign_bare (by simp [Complex.mul_im,hi]) hD h₁
  constructor
  · refine Complex.pos_iff.mpr ⟨?_,hi.symm⟩
    have he := (Complex.pos_iff.mp hq).1
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
    exact pos_of_mul_pos_right he hb.le
  intro C b hC
  have hg := h₂ _ hC (fun j => windowed_smooth h hu hw ρ _ _ _ _ _ _ _ _ _ j)
  have hn' : (n₀:ℂ)*breadth W ≠ 0 := by positivity
  rw [window_extract h hu hw ρ hn hW,window_extract h hu hw ρ hn hW,← div_div,
    ratio_plain hD.ne',div_right_comm,mul_div_mul_left _ _ hn'] at hg
  exact hg

end Atlas

end Exciton
