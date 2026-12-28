module

public import Exciton.CirclePairs
public import Exciton.CalmTemperature

/-! Local alignment of the microscopic angular ensemble at every edge independently of the torus volume. -/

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

include hN in
theorem translation_error (ht : tested h hu hw 0 (N:=N) m β v κ a F γ)
    (hL : 2 * Fan.count (Arm d) r < L) (hm : m ≤ Fintype.card (Sites s r N))
    (o : Point N) (i : Axis d) (u : Point N) :
    let W := density h hu hw (N:=N) 0 m β v κ
    bulkPhase L W u (Torus.tip (u,i)) ≤ bulkPhase L W o (Torus.tip (o,i)) + 16424*γ := by
  have he (x : Point N) := density_contrast h hu hw hN ht hL hm
    (show x ≠ Torus.tip (x,i) from fun hx => Torus.proper hN 0 (x,i) hx.symm) true true
  have hh := contrast_shift (U:=U) (w:=w) h hN m β v κ o (Torus.tip (o,i)) (u-o) true true
  rw [show o + (u-o) = u by abel,show Torus.tip (o,i)+(u-o) = Torus.tip (u,i) by
    simp only [Torus.tip]; abel] at hh
  dsimp only
  linarith [(abs_le.mp (he u)).2,(abs_le.mp (he o)).1]

theorem face_sum (hf : (motif d).Coefficients s r hw hu a F) (ha : 0 ≤ a) :
    ∑ i : Axis d, faceTotal h hu hw a ((motif d).transverse s r hw hu a F) i ≤
      40000000 * (a/(1024*s)) := by
  apply (sum_le_sum fun i (_ : i ∈ univ) => (face_total_bounds h hu hw hf ha i).2).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (show (Fintype.card (Axis d) : ℝ) ≤ 3 by
    exact_mod_cast dim_le d) (by positivity : 0 ≤ 12*(1024*a/s))).trans
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos _
  field_simp
  linarith

def angleMesh (d : Bool) (r : ℕ) := 2 * Fan.count (Arm d) r + 1

instance angleMesh_pos (d : Bool) (r : ℕ) : NeZero (angleMesh d r) := ⟨by unfold angleMesh; omega⟩

theorem mesh_large (d : Bool) (r T : ℕ) [NeZero T] :
    2 * Fan.count (Arm d) r < angleMesh d r * T :=
  Nat.le_mul_of_pos_right _ (NeZero.pos T)

end Atlas

end Exciton
