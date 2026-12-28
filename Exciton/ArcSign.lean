module

public import Exciton.ArcRoom
public import Exciton.ArcContinuity

/-! At a real tilt nonvanishing implies positivity for every angular reading, including the species-difference angle. -/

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

def unbroken (β v κ : ℝ) (m : ℕ) (u : ℝ) :=
  ∀ (θ : Point N → ℂ), (∀ i, (θ i).im = 0) → ∀ ψ, phaseRoom ψ →
    readSource h hu hw ρ β v κ m θ (noneAt N) u ψ ≠ 0

theorem zero_difference (hv : unbroken (N:=N) h hu hw ρ β τ₀ κ m₀ c)
    (hr : ∀ i, (θ i).im = 0) :
    0 < (readSource h hu hw ρ β τ₀ κ m₀ θ (noneAt N) c 0).re := by
  by_contra! he
  let n := 2*Fan.count (Arm d) r + 1
  have hn : 0 < n := Nat.succ_pos _
  have hu' (p : Point N → Fin n) :
      (readSource h hu hw ρ β τ₀ κ m₀ (mesh n ∘ p) (noneAt N) c 0).re ≤ 0 :=
    same_sign (blank_cont h hu hw ρ β τ₀ κ m₀ c 0)
      (fun _ hθ => read_real h hu hw ρ β τ₀ κ m₀ hθ c rfl)
      (fun _ hθ => hv _ hθ 0 room_zero) hr (fun _ => real_mesh ..) he
  have hh := sum_nonpos (s:=univ) (fun p _ => hu' p)
  rw [← Complex.re_sum] at hh
  simp only [read_tag,reading,word_blank,Matrix.mul_one,← trace_sum,← Matrix.sum_mul] at hh
  rw [full_meter_sum (L:=n) h hu hw κ (Nat.lt_succ_self _),Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_mul,
    trace_smul,smul_eq_mul] at hh
  have ht := (building h hu hw N).thermal_adj
    (bundle_adj (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)) β τ₀
  have hp := (Complex.pos_iff.mp (trace_tagged ht m₀ c)).1
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.re_ofReal_mul] at hh
  exact (not_le.mpr (mul_pos (pow_pos (by exact_mod_cast hn) _) hp)) hh

theorem real_positive (hv : unbroken (N:=N) h hu hw ρ β τ₀ κ m₀ c)
    (hr : ∀ i, (θ i).im = 0) {ψ : ℂ} (hψ : phaseRoom ψ) :
    0 < readSource h hu hw ρ β τ₀ κ m₀ θ (noneAt N) c ψ :=
  room_positive (read_phase_cont h hu hw ρ β τ₀ κ m₀ c θ)
    (fun _ hh => read_real h hu hw ρ β τ₀ κ m₀ hr c hh.1)
    (hv θ hr) (zero_difference h hu hw ρ hv hr) hψ

end Atlas

end Exciton
