module

public import Exciton.CircleTranslate
public import Exciton.CircleMass
public import Exciton.MirrorGrid

/-! Covariance and complementary-filling symmetry for the physical sum on the two selected trees. -/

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

variable {m : ℕ} {ξ χ : Point N → ℝ}

omit [NeZero r] in
theorem tree_shift (t o : Point N) (b : Bool) (x : Wood d s r) :
    shiftCell (side s r) t (treePoint h o b x) = treePoint h (o+t) b x := by
  simp only [treePoint,shiftCell,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.prodCongr_apply]
  rfl

include hN in
omit [NeZero r] in
theorem contrast_shift (m : ℕ) (β v κ : ℝ) (o u t : Point N) (b c : Bool) :
    contrast h w U β v κ m (o+t) (u+t) b c = contrast h w U β v κ m o u b c := by
  simp only [contrast,← tree_shift,specimen,translate_pair hN]

include hN in
omit [NeZero r] in
theorem contrast_complement (he : ∀ i, Even (side s r i * N i)) {n : ℕ}
    (hm : m+n = Fintype.card (Sites s r N)) (β v κ : ℝ)
    {o u : Point N} (ho : o ≠ u) (b c : Bool) :
    contrast h w U β v κ m o u b c = contrast h w U β v κ n o u b c := by
  have hd := (Mirror.symmetry (fun i => (hN i).trans
    (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i)))) he (specimen h w v N) hm U β).2.1
  refine congrArg (_ * ·) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  rw [hd _ _ (show treePoint h o b x ≠ treePoint h u c y by
    intro hh
    apply ho
    simpa only [cell_treePoint] using congrArg (cell (side s r) N) hh)]

include hN in
theorem density_contrast (ht : tested h hu hw 0 (N:=N) m β v κ a F γ)
    (hL : 2 * Fan.count (Arm d) r < L) (hm : m ≤ Fintype.card (Sites s r N))
    {o u : Point N} (ho : o ≠ u) (b c : Bool) :
    |bulkPhase L (density h hu hw 0 m β v κ) o u - contrast h w U β v κ m o u b c| ≤
      8212*γ := by
  rw [← ht.cosine]
  exact (observed_contrast h hu hw hN (fun θ hθ => (ht θ hθ).1) hL hm ho b c).2

end Atlas

end Exciton
