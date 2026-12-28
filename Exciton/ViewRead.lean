module

public import Exciton.CalmBoth
public import Exciton.ViewSpec

/-! Complementary fillings use the same positive density and the same real microscopic readout. -/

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
  {S R' : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {ξ χ : Point N → ℝ}

variable {R : ℕ} {tol : ℝ} {n : ℕ}

variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w} {ρ : Axis d → ℝ}

theorem tested.real_order (ht : tested h hu hw 0 (N:=N) n β v κ a F γ)
    {o u : Point N} (ho : o ≠ u) (ξ : Point N → ℝ) :
    |(detected h hu hw 0 n β v κ o u true true (realLift ξ)).re -
      Real.cos (ξ o - ξ u)| ≤ 8212*γ := by
  have hh := detected_close h hu hw 0 (ht (realLift ξ) (fun _ => rfl)).1 ho true true
  have hn := harmonic_norm o u (θ₀:=realLift ξ) (fun _ => rfl)
  have he : harmonic o u (realLift ξ) ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_eq_of_ne hn one_ne_zero)
  rw [div_sub_one he,norm_div,hn,div_one] at hh
  have hx := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re] at hx
  have hr : (harmonic o u (realLift ξ)).re = Real.cos (ξ o - ξ u) := by
    simp [harmonic,realLift,Complex.exp_re]
  rwa [hr] at hx

include hN in
theorem tested.signal (ht : tested h hu hw 0 (N:=N) n β v κ a F γ)
    (he : ∀ i, Even (side s r i * N i)) (hm : m ≤ Fintype.card (Sites s r N))
    (hn : related (Fintype.card (Sites s r N)) m n)
    (hL : angleMesh d r ≤ L) {o u : Point N} (ho : o ≠ u) :
    angularMean L (density h hu hw 0 n β v κ)
      (fun ξ => (detected h hu hw 0 n β v κ o u true true (realLift ξ)).re) =
      contrast h w U β v κ m o u true true := by
  have hh : n ≤ Fintype.card (Sites s r N) := by unfold related at hn; omega
  have hL' : 2 * Fan.count (Arm d) r < L := hL
  rw [← ht.mean]
  apply (observed_contrast h hu hw hN (fun θ hθ => (ht θ hθ).1) hL' hh ho true true).1.trans
  rcases hn with rfl|hn
  · rfl
  exact (contrast_complement h hN he hn β v κ ho true true).symm

include hN in
theorem tested.mass (ht : tested h hu hw ρ (N:=N) n β v κ a F γ)
    (he : ∀ i, Even (side s r i * N i)) (hn : related (Fintype.card (Sites s r N)) m n)
    (hL : angleMesh d r ≤ L) (hg : 4*γ ≤ 1/1000000) (he' : 65696*γ ≤ tol) :
    NearCosine (N:=N) (side s r) (faceTotal h hu hw a κ) ρ tol (density h hu hw ρ n β v κ) ∧
    ∑ f : Point N → Fin L, density h hu hw ρ n β v κ (gridAngle L f) =
      (L:ℝ)^Fintype.card (Point N) * responseMass (specimen h w v N) m U β ρ := by
  refine ⟨⟨ht.positive,fun θ φ i hi => ((ht.near hg).2 θ φ i hi).trans he'⟩,?_⟩
  rw [density_sum h hu hw hN ρ n β v κ hL]
  rcases hn with rfl|hn
  · rfl
  have hh := (Mirror.symmetry (fun i => (hN i).trans
    (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i)))) he (specimen h w v N) hn U β).1
  exact congrArg ((L:ℝ)^Fintype.card (Point N) * ·) (hh _ _).symm

end Atlas

end Exciton
