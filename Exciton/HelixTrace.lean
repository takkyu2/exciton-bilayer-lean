module

public import Exciton.HelixHeat
public import Exciton.HelixLens
public import Exciton.HelixWord

/-! Exact cancellation under a common rotation, including any transverse insertions. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

open Helix

theorem source_turn (β v κ : ℝ) (m : ℕ) (θ : Point N → ℂ) (u w z : ℂ)
    (hc : clear C) :
    readSource h hu hw ρ β v κ m (fun o => θ o + z) C u w =
      totalGain z C * readSource h hu hw ρ β v κ m θ C u w := by
  have he := invariant (building h hu hw N) z (assign h hu hw N) (routes h hu hw N)
    (cellAngle h hu hw N ρ) β v m u w
  simp only [read_tag,reading]
  conv_rhs =>
    rhs
    rw [← preserves_trace tally z,Helix.product,Helix.product,Helix.product,he.1,he.2,collect_lens]
  rw [← smul_eq_mul (totalGain z C),← trace_smul,← Matrix.smul_mul,← Matrix.smul_mul,← Matrix.mul_smul,words_roll z κ hc]

theorem cosine_turn (θ : Point N → ℂ) (z : ℂ) :
    P.cosineField (fun i => θ i + z) = P.cosineField θ := by
  simp only [cosineField,landscape,cosineTerm,copyAngle,add_sub_add_right_eq_sub]

theorem curve_turn (θ : Point N → ℂ) (z : ℂ) (hc : clear C) (ψ u : ℂ) :
    P.curve hN (fun o => θ o + z) C ψ u = P.curve hN θ C ψ u := by
  have hr : (P.atPoint (fun o => θ o + z) C ψ u).reference hN P.m =
      totalGain z C * (P.atPoint θ C ψ u).reference hN P.m := by
    rw [P.ref_turn hN θ,P.ref_turn hN θ θ,adjustment,adjustment,P.cosine_turn,P.symbol_roll,
      mul_assoc,mul_assoc,mul_assoc]
  have he : (P.atPoint (fun o => θ o + z) C ψ u).exactRead P.m =
      totalGain z C * (P.atPoint θ C ψ u).exactRead P.m :=
    source_turn (h:=h) (hu:=hu) (hw:=hw) P.ρ P.β P.v P.κ₀ P.m θ
      (P.atPoint θ C ψ u).fugacity ψ z hc
  have hm : totalGain z C ≠ 0 := prod_ne_zero_iff.mpr fun o _ => gain_ne z (C o)
  rw [curve,curve,Scene.ratio,Scene.ratio,hr,he,mul_div_mul_left _ _ hm]

end Tide

end Atlas

end Exciton
