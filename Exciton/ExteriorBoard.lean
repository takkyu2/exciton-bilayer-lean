module

public import Exciton.SlotNormal
public import Exciton.ExteriorJoint

/-! Exact contact correction to the finite-angle generator of the two-hopping lattice. -/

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

theorem board_source (z : ℂ) :
    Desk.pull (basis h hu hw N) ((building h hu hw N).spinSource univ z) =
      Desk.field boardCharge z := by
  ext σ τ
  simp only [Desk.pull_apply,spinSource,Desk.field,diagonal_apply,
    Equiv.apply_eq_iff_eq]
  change (if σ = τ then z * ((∑ a, quantum h hu hw σ a : ℝ):ℂ) else 0) = _
  rw [placed_number,number_law h hu hw σ]
  rfl

theorem board_split (hd : SignsAt h hu hw N δ) (ha : β*τ₀^2 = a*U)
    (hk : κ ≠ 0) (z : ℂ) :
    Desk.pull (basis h hu hw N) ((-(β*τ₀^2)) • (building h hu hw N).network
      (station h hu hw N) (routes h hu hw N) (assign h hu hw N) δ (phaseAt h hu hw N ρ)) +
      Desk.pull (basis h hu hw N) ((building h hu hw N).spinSource univ z) =
    (baseline h hu hw hN a:ℂ) • 1 + blockGas h hu hw ρ a κ z := by
  have hr : ((chargeShift h hu hw hN).re:ℂ) = chargeShift h hu hw hN :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (shift_real h hu hw hN)).symm
  rw [ha,← neg_mul,pull_real,network_eq h hu hw hN ρ hd,board_source,
    tilted_matrix,remove_price h hu hw hN ρ a hk,baseline,Complex.ofReal_add,
    Complex.ofReal_mul (-a*U),hr,add_smul,add_assoc]

include hN in
theorem sample_board (hd : SignsAt h hu hw N δ) (ha : β*τ₀^2 = a*U)
    (hk : κ ≠ 0) (hs : footprint (station h hu hw N) I ⊆ S) (hr : R ⊆ S)
    (hn : (building h hu hw N).Transfer (basis h hu hw N) S M J) (z z' : ℂ) :
    let D := building h hu hw N
    let G := station h hu hw N
    let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
    (Fintype.card (Fock (Sites s r N)):ℂ) * D.markedSample G V β τ₀ I R
      (D.gain G V (β*τ₀^2) Iᶜ) (M * exp (populationSource (Sites s r N) z z')) *
        meanTrace (D.force S) =
      Complex.exp (baseline h hu hw hN a:ℂ) * D.jointTrace G V S I R β τ₀ J
        (D.amendments (basis h hu hw N) S G (routes h hu hw N) (assign h hu hw N)
          δ (phaseAt h hu hw N ρ) (β*τ₀^2) I z z') (blockGas h hu hw ρ a κ (z+z')) := by
  exact (building h hu hw N).joint_formula (Tile.external (plan h hu hw d) N).directs
    (hd ρ) hs hr hn (board_split h hu hw hN ρ hd ha hk (z+z'))

end Atlas

end Exciton
