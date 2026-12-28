module

public import Exciton.TideUniform
public import Exciton.SlotPressure

/-! The mass of the positive angular representation is the microscopic counterflow partition. -/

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

def canonicalWeight (m : ℕ) (β v : ℝ) :=
  let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
  exp ((building h hu hw N).thermal V β v) * sectionAt (Sites s r N) m m

include hN in
theorem canonical_mass (m : ℕ) (β v : ℝ) :
    (canonicalWeight (N:=N) h hu hw ρ m β v).trace =
      (Real.exp (β*(building h hu hw N).offset) * microscopic h w N m v β U ρ : ℝ) := by
  let D := building h hu hw N
  let g := routes h hu hw N
  let α := assign h hu hw N
  let θ := cellAngle h hu hw N ρ
  have hr := (Tile.external (plan h hu hw d) N).directs
  have he := D.packet_eq hr.proper θ α m β v
  have hi := Magnet.positive_trace
    (exp_positive (D.thermal_adj (bundle_adj α g θ) β v)).posSemidef
    (Matrix.nonneg_iff_posSemidef.mp (section_cut (Sites s r N) m m).ge)
  refine Complex.ext ?_ hi.2.symm
  rw [Complex.ofReal_re,microscopic,Tile.seamZ,motif_eq h hu hw d v,
    (complete h hu hw d).twisted hN]
  exact he

include hN in
theorem mass_mesh (m : ℕ) (β v κ : ℝ) (hL : 2 * Fan.count (Arm d) r < L) :
    ∑ u : Point N → Fin L, microSector h hu hw ρ β v κ m (mesh L ∘ u) (noneAt N) =
      (L:ℂ)^Fintype.card (Point N) *
        (Real.exp (β*(building h hu hw N).offset) * microscopic h w N m v β U ρ : ℝ) := by
  rw [sum_micro h hu hw ρ β v κ m _ hL,word_blank,Matrix.mul_one,← canonical_mass h hu hw hN]
  rfl

def canonicalMean (m : ℕ) (β v : ℝ) (A : Mat (Fock (Sites s r N))) :=
  (canonicalWeight (N:=N) h hu hw ρ m β v * A).trace / (canonicalWeight (N:=N) h hu hw ρ m β v).trace

theorem ratio_mesh (m : ℕ) (β v κ : ℝ) (C : Point N → Option Letter)
    (hL : 2 * Fan.count (Arm d) r < L) :
    canonicalMean h hu hw ρ m β v (wordInsertion h hu hw κ C) =
      (∑ u : Point N → Fin L, microSector h hu hw ρ β v κ m (mesh L ∘ u) C) /
      ∑ u : Point N → Fin L, microSector h hu hw ρ β v κ m (mesh L ∘ u) (noneAt N) := by
  have hp : 0 < L := Nat.zero_lt_of_lt hL
  rw [sum_micro h hu hw ρ β v κ m _ hL,sum_micro h hu hw ρ β v κ m _ hL,
    word_blank,Matrix.mul_one,mul_div_mul_left _ _ (pow_ne_zero _
      (Nat.cast_ne_zero.mpr hp.ne'))]
  rfl

end Atlas

end Exciton
