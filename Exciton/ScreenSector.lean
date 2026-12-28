module

public import Exciton.ScreenLow
public import Exciton.ScreenLetters
public import Exciton.ScreenResolution

/-! The empty term in the microscopic canonical decomposition is exactly the calibrated sector trace. -/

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

open Layout Thermal Ribbon Expansion
variable {θ : BlockId s r N → ℂ} {L : ℕ}
    {C : Point N → Option Letter} {β τ₀ a : ℝ} {M : Mat (Fock (Sites s r N))}
    {H : Mat (Board s r N)} {δ : BayPair h hu hw N → ℝ}

theorem board_weight (a : ℝ) (hk : κ ≠ 0) (z : ℂ) (q : ℝ) (J : Mat (Board s r N))
    (he : ∀ i, Even (side s r i * N i)) :
    fixedTrace boardCharge q (J * exp ((-a*U) • spinBoard h hu hw hN ρ)) =
      Complex.exp ((baseline h hu hw hN a:ℂ)-z*q) *
        fixedTrace boardCharge q (J * exp (blockGas h hu hw ρ a κ z)) := by
  have hr : ((chargeShift h hu hw hN).re:ℂ) = chargeShift h hu hw hN :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (shift_real h hu hw hN)).symm
  have hh := fixed_insert ((preserves_charge h hu hw hN ρ he).smul (-a*U)) z q J
  rw [tilted_matrix,remove_price h hu hw hN ρ a hk,← add_assoc,← add_smul,
    fixed_price] at hh
  rw [Complex.exp_sub,div_mul_eq_mul_div,baseline,Complex.ofReal_add,
    Complex.ofReal_mul (-a*U),hr,hh,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

theorem screen_action (κ : ℝ) (θ : BlockId s r N → ℂ) (C : Point N → Option Letter) :
    (building h hu hw N).MovesAs
      (fullMeter h hu hw κ (θ ∘ spineId s r) * wordInsertion h hu hw κ C)
      ((Desk.pull (basis h hu hw N)).symm
        (angularMeter θ κ * tensor (observe s r κ C))) := by
  have hl := (reports_lens h hu hw κ (θ ∘ spineId s r)).collect_spin univ
  have hn := (reports_letters h hu hw κ C).collect_spin univ
  rw [all_lenses s κ θ] at hl
  rw [all_letters] at hn
  rw [map_mul]
  exact hl.times hn

theorem low_screen (he : ∀ i, Even (side s r i * N i)) (ha : β*τ₀^2 = a*U) (F : ℝ)
    (hk : (motif d).transverse s r hw hu a F ≠ 0)
    (θ : BlockId s r N → ℂ) (C : Point N → Option Letter) (p : ℕ) :
    let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
    let k := (motif d).transverse s r hw hu a F
    (building h hu hw N).coefficient (station h hu hw N) V β τ₀ p
      (fullMeter h hu hw k (θ ∘ spineId s r) * wordInsertion h hu hw k C) ∅ ∅ =
      Complex.exp ((baseline h hu hw hN a:ℂ) - (a*F:ℝ)*magnetization s r N p) *
        sector h hu hw ρ C θ a F p := by
  intro V k
  obtain ⟨δ,hd⟩ := sign_choice h hu hw hN he
  have hh := (building h hu hw N).blank_measure (Tile.external (plan h hu hw d) N).directs
    (hd ρ) (basis h hu hw N) _ (number_law h hu hw) (screen_action h hu hw k θ C) p β τ₀
  rw [network_eq h hu hw hN ρ hd,ha,← neg_mul,AlgEquiv.apply_symm_apply,
    board_weight h hu hw hN ρ a hk (a*F:ℝ) _ _ he,Matrix.mul_assoc] at hh
  exact hh

end Atlas

end Exciton
