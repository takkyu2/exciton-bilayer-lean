module

public import Exciton.ExteriorCells
public import Exciton.ExteriorPrice

/-! The full tilted Fock trace is a finite sum of joint traces with one common exterior matrix. -/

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
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

def gasTerm (δ : BayPair h hu hw N → ℝ) (β v a κ : ℝ) (z z' : ℂ)
    (J : Finset (Point N) → Mat (Fock (Sites s r N) × Board s r N))
    (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N)) :=
  let D := building h hu hw N
  let G := station h hu hw N
  let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
  let Q := markedCells h hu hw I R
  let S := fullCells s r Q
  D.jointTrace G V S I R β v (J Q)
    (D.amendments (basis h hu hw N) S G (routes h hu hw N) (assign h hu hw N)
      δ (phaseAt h hu hw N ρ) (β*v^2) I z z') (blockGas h hu hw ρ a κ (z+z')) /
    meanTrace (D.force S)

def sourceTrace (β v : ℝ) (z z' : ℂ) (M : Mat (Fock (Sites s r N))) :=
  let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
  (M * exp (populationSource (Sites s r N) z z') *
    exp ((building h hu hw N).thermal V β v)).trace

theorem trace_board (hd : SignsAt h hu hw N δ) (ha : β*τ₀^2 = a*U) (hk : κ ≠ 0)
    {B : Finset (Point N) → Mat (Fock (Sites s r N) × Board s r N)}
    (hn : ∀ Q, (building h hu hw N).Transfer (basis h hu hw N) (fullCells s r Q) M (B Q))
    (z z' : ℂ) :
    sourceTrace h hu hw ρ β τ₀ z z' M =
      Complex.exp (baseline h hu hw hN a:ℂ) * ∑ I : Finset (BayPair h hu hw N),
        ∑ R ∈ ((footprint (station h hu hw N) I)ᶜ).powerset,
          gasTerm h hu hw ρ δ β τ₀ a κ z z' B I R := by
  let D := building h hu hw N
  have hh := D.all_marks (Tile.external (plan h hu hw d) N).directs (cellAngle h hu hw N ρ)
    β τ₀ (M * exp (populationSource (Sites s r N) z z'))
  unfold meanTrace at hh
  rw [div_eq_iff (by positivity)] at hh
  unfold sourceTrace
  rw [hh,sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun R _ => ?_
  obtain ⟨h₁,h₂⟩ := marks_cover h hu hw I R
  dsimp only [gasTerm]
  rw [mul_comm _ (Fintype.card (Fock (Sites s r N)):ℂ),← mul_div_assoc,
    eq_div_iff (D.force_weight _)]
  exact sample_board h hu hw hN ρ hd ha hk h₁ h₂ (hn _) z z'

end Atlas

end Exciton
