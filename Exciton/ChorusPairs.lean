module

public import Exciton.ChorusSite
public import Exciton.NettingGibbs

/-! The real part of a transverse reading is exactly a signed double sum of single-site exciton correlations. -/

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

def treePoint (h : Wide s r) (o : Point N) (b : Bool) (x : Wood d s r) : Sites s r N :=
  (coordinates (side s r) N).symm (pack (treeAt h (!b) x),o)

omit [NeZero r] in
theorem cell_treePoint (o : Point N) (b : Bool) (x : Wood d s r) :
    cell (side s r) N (treePoint h o b x) = o :=
  congrArg Prod.snd ((coordinates (side s r) N).apply_symm_apply _)

def tint (x : Wood d s r) :=
  (color (majority (Shaft (Arm d) s r) (Bud (Arm d) r)) x).re

omit [NeZero s] [NeZero r] in
theorem tint_sign (x : Wood d s r) : tint x = 1 ∨ tint x = -1 := by
  unfold tint color
  split <;> simp

theorem bare_sum (o : Point N) (b e : Bool) :
    bare h hu hw o b e = ∑ x : Wood d s r, tint x • ferry (treePoint h o b x) e := by
  unfold bare singing
  refine sum_congr rfl fun x _ => ?_
  change color (majority (Shaft (Arm d) s r) (Bud (Arm d) r)) x •
    ferry (treePoint h o b x) e = _
  rw [← Complex.coe_smul]
  unfold tint color
  split <;> simp

def contrast (h : Wide s r) (w U β v κ : ℝ) (m : ℕ) (o u : Point N) (b c : Bool) :=
  κ^2 * ∑ x : Wood d s r, ∑ y : Wood d s r, tint x * tint y *
    (G (grid (specimen h w v N)) m U β 0 (treePoint h o b x) (treePoint h u c y)).re

include hN in
theorem twin_mean (hm : m₀ ≤ Fintype.card (Sites s r N)) (β v κ : ℝ)
    {o u : Point N} (ho : o ≠ u) (b c : Bool) :
    (canonicalMean h hu hw 0 m₀ β v (wordInsertion h hu hw κ (twinLetter o u b c))).re =
      contrast h w U β v κ m₀ o u b c := by
  rw [twin_word h hu hw ho,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    mean_mul,bare_sum,bare_sum,Matrix.sum_mul,mean_sum,contrast]
  refine congrArg (_ * ·) (sum_congr rfl fun x _ => ?_)
  rw [Matrix.mul_sum,mean_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mean_mul]
  exact congrArg (_ * ·) (site_mean h hu hw hN hm β v _ _)

end Atlas

end Exciton
