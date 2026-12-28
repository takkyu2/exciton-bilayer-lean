module

public import Exciton.ArcSign

/-! All terms in the real-axis and regularity requirements follow from the physical model. -/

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

def profile (β v κ : ℝ) (m : ℕ) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (W c : ℝ) (D ψ t : ℂ) :=
  readSource h hu hw ρ β v κ m θ C (c+t/W) ψ / D

theorem profile_shape (hr : ∀ o, (θ o).im = 0) (hψ : z.im = 0) (hD : D₀ ≠ 0)
    (hW : 1 ≤ W) (hγ : 0 < γ) (hγ' : γ ≤ 1/1000000)
    (hb : Glide.band (profile h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c D₀ z)
      (Fintype.card (Point N)) γ)
    (ht : ∀ t : ℂ, |t.re| ≤ 1/4 → 1 ≤ |t.im| → |t.im| ≤ Real.pi*W →
      ‖profile h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c D₀ z t‖ ≤
        Real.exp (-(Fintype.card (Point N):ℝ)/10)) :
    Shape (profile h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c D₀ z)
      (Fintype.card (Point N)) γ W := by
  refine ⟨by positivity,hγ,hγ',hW,?_,hb,?_,ht⟩
  · unfold profile
    simp only [read_tag,tagged_eq]
    exact (tag_diff _ _ _ _ _).div_const _
  intro x _
  rw [profile,profile,ratio_plain hD]
  simp only [zero_div,add_zero,← Complex.ofReal_div,← Complex.ofReal_add]
  exact ratio_real (read_real h hu hw ρ _ _ _ _ hr _ hψ) (read_real h hu hw ρ _ _ _ _ hr _ hψ)

theorem profile_active
    (D : (Point N → ℂ) → ℂ)
    (hb : ∀ θ : Point N → ℂ, (∀ o, (θ o).im = 0) → ∀ ψ, phaseRoom ψ →
      Glide.band (profile h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c (D θ) ψ)
        (Fintype.card (Point N)) γ) :
    unbroken (N:=N) h hu hw ρ β τ₀ κ m₀ c := by
  intro θ hr ψ hψ he
  have ht := (Real.exp_pos _).trans_le (hb θ hr ψ hψ 0 (by simp)).1
  simp [profile,he] at ht

end Atlas

end Exciton
