module

public import Exciton.ArcProjection

/-! Common contour comparison for two distinct angle fields. Only the denominator needs real angles. -/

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

theorem cross_projection (hW : 1 ≤ W) (hγ : 0 < γ) (hγ' : γ ≤ 1/1000000)
    (hs : 128*(1+Real.pi*W) ≤ γ*Fintype.card (Point N))
    (D : (Point N → ℂ) → ℂ)
    (hb : ∀ θ : Point N → ℂ, (∀ o, (θ o).im = 0) → ∀ ψ, phaseRoom ψ →
      Glide.band (profile h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c (D θ) ψ)
        (Fintype.card (Point N)) γ)
    (hr : ∀ o, (θ o).im = 0) (hD : 0 < D θ)
    (ht : ∀ ψ, phaseRoom ψ →
      distant (profile h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c (D θ) ψ)
        (Fintype.card (Point N)) W) :
    ∀ (φ : Point N → ℂ) (C : Point N → Option Letter) (b : ℂ),
      (∀ ψ, phaseRoom ψ → Close
        (profile h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c (D θ) ψ)
        (profile h hu hw ρ β τ₀ κ m₀ φ C W c (b*D θ) ψ) (Fintype.card (Point N)) γ W) →
      ‖microSector h hu hw ρ β τ₀ κ m₀ φ C /
        microSector h hu hw ρ β τ₀ κ m₀ θ (noneAt N) / b - 1‖ ≤ 8212*γ := by
  let n := Fintype.card (Sites s r N) + 1
  have hx := profile_active h hu hw ρ D hb
  have hf (j : Fin n) : Shape
      (windowed h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c (D θ) j)
      (Fintype.card (Point N)) γ W := profile_shape h hu hw ρ hr (room_mesh j).1 hD.ne' hW hγ hγ'
    (hb θ hr _ (room_mesh j)) (ht _ (room_mesh j))
  have hp (j : Fin n) :
      0 < windowed h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c (D θ) j 0 := by
    rw [windowed,zero_div,add_zero]
    exact div_pos (real_positive h hu hw ρ hx hr (room_mesh j)) hD
  intro φ C b he
  have hn : Fintype.card (Sites s r N) < n := Nat.lt_succ_self _
  let : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  have hh : ∀ j : Fin n, Close
      (windowed h hu hw ρ β τ₀ κ m₀ θ (noneAt N) W c (D θ) j)
      (windowed h hu hw ρ β τ₀ κ m₀ φ C W c (b*D θ) j) (Fintype.card (Point N)) γ W :=
    fun j => he _ (room_mesh j)
  have hg := (arc_compare hf hp hs).2 _ hh (fun j => windowed_smooth h hu hw ρ _ _ _ _ _ _ _ _ _ j)
  have hb' := breadth_positive hW
  have hn' : (n:ℂ)*breadth W ≠ 0 := by positivity
  rw [window_extract h hu hw ρ hn hW,window_extract h hu hw ρ hn hW,← div_div,
    ratio_plain hD.ne',div_right_comm,mul_div_mul_left _ _ hn'] at hg
  exact hg

end Atlas

end Exciton
