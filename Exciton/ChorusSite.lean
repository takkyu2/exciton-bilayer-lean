module

public import Exciton.ChorusWord
public import Exciton.FerryPhysical

/-! Exact on-site canonical mean on the repeated nearest-neighbor grid, including cancellation of the reference energy. -/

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

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

include hN in
theorem site_mean (hm : m₀ ≤ Fintype.card (Sites s r N)) (β v : ℝ)
    (x y : Sites s r N) :
    (canonicalMean h hu hw 0 m₀ β v (Embed.observe x y)).re =
      (G (grid (specimen h w v N)) m₀ U β 0 x y).re := by
  let D := building h hu hw N
  let g := routes h hu hw N
  let α := assign h hu hw N
  have hg : Proper g := (Tile.external (plan h hu hw d) N).directs.proper
  have he : (canonicalWeight (N:=N) h hu hw 0 m₀ β v).trace =
      (D.packet α g 0 m₀ β v:ℂ) := by
    have hz := canonical_mass h hu hw hN 0 m₀ β v
    rw [canonicalWeight,angle_off] at hz ⊢
    have hr := congrArg Complex.re hz
    rw [Complex.ofReal_re] at hr
    rw [hz,← hr]
    rfl
  have hp : 0 < D.packet α g 0 m₀ β v := by
    rw [D.packet_eq hg]
    exact mul_pos (Real.exp_pos _) (Z_pos _ hm _ _ _ _)
  rw [canonicalMean,he,Complex.div_ofReal_re,canonicalWeight,angle_off,
    D.read_physical hg α m₀ hm β v,← trace_grid h hu hw hN,
    mul_div_cancel_left₀ _ hp.ne']

theorem mean_mul (m : ℕ) (β v : ℝ) (A : Mat (Fock (Sites s r N))) (q : ℝ) :
    (canonicalMean h hu hw 0 m β v (q • A)).re =
      q * (canonicalMean h hu hw 0 m β v A).re := by
  rw [canonicalMean,canonicalMean,Matrix.mul_smul,trace_smul,smul_div_assoc,
    Complex.smul_re,smul_eq_mul]

theorem mean_sum {X : Type} [Fintype X] (m : ℕ) (β v : ℝ)
    (A : X → Mat (Fock (Sites s r N))) :
    (canonicalMean h hu hw 0 m β v (∑ x, A x)).re =
      ∑ x, (canonicalMean h hu hw 0 m β v (A x)).re := by
  rw [canonicalMean,Matrix.mul_sum,Matrix.trace_sum,Finset.sum_div,Complex.re_sum]
  rfl

end Atlas

end Exciton
