module

public import Exciton.ScreenSector

/-! For each tilt, angle and insertion, localize all non-spin degrees of freedom in the common trace formula. -/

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

def probe (κ : ℝ) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (Q : Finset (Point N)) :=
  (reports_lens h hu hw κ θ).displayAt Q * (reports_letters h hu hw κ C).displayAt Q

def reading (κ : ℝ) (θ : Point N → ℂ) (C : Point N → Option Letter) :=
  fullMeter h hu hw κ θ * wordInsertion h hu hw κ C

theorem reading_sum (κ : ℝ) (hL : 2 * Fan.count (Arm d) r < L) (C : Point N → Option Letter) :
    ∑ u : Point N → Fin L, reading h hu hw κ (mesh L ∘ u) C =
      (L:ℂ)^Fintype.card (Point N) • wordInsertion h hu hw κ C := by
  unfold reading
  rw [← Finset.sum_mul,full_meter_sum h hu hw κ hL,Matrix.smul_mul,Matrix.one_mul]

theorem reading_transfer (κ : ℝ) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (Q : Finset (Point N)) :
    (building h hu hw N).Transfer (basis h hu hw N) (fullCells s r Q)
      (reading h hu hw κ θ C) (probe h hu hw κ θ C Q) :=
  ((reports_lens h hu hw κ θ).collect_joint Q).times
    ((reports_letters h hu hw κ C).collect_joint Q)

theorem reading_gas (hd : SignsAt h hu hw N δ) (ha : β*τ₀^2 = a*U) (hk : κ ≠ 0)
    (θ : Point N → ℂ) (C : Point N → Option Letter) (z z' : ℂ) :
    sourceTrace h hu hw ρ β τ₀ z z' (reading h hu hw κ θ C) =
      Complex.exp (baseline h hu hw hN a:ℂ) * ∑ I : Finset (BayPair h hu hw N),
        ∑ R ∈ ((footprint (station h hu hw N) I)ᶜ).powerset,
          gasTerm h hu hw ρ δ β τ₀ a κ z z' (probe h hu hw κ θ C) I R :=
  trace_board h hu hw hN ρ hd ha hk (reading_transfer h hu hw κ θ C) z z'

def microSector (β v κ : ℝ) (m : ℕ) (θ : Point N → ℂ) (C : Point N → Option Letter) :=
  let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
  (exp ((building h hu hw N).thermal V β v) * sectionAt (Sites s r N) m m *
    reading h hu hw κ θ C).trace

theorem sum_micro (β v κ : ℝ) (m : ℕ) (C : Point N → Option Letter)
    (hL : 2 * Fan.count (Arm d) r < L) :
    let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
    ∑ u : Point N → Fin L, microSector h hu hw ρ β v κ m (mesh L ∘ u) C =
      (L:ℂ)^Fintype.card (Point N) *
        (exp ((building h hu hw N).thermal V β v) * sectionAt (Sites s r N) m m *
          wordInsertion h hu hw κ C).trace := by
  unfold microSector
  rw [← trace_sum,← Matrix.mul_sum,reading_sum h hu hw κ hL,Matrix.mul_smul,
    trace_smul,smul_eq_mul]

end Atlas

end Exciton
