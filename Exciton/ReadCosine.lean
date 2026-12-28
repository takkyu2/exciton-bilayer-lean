module

public import Exciton.ReadMajor
public import Exciton.BeatIdeal

/-! The ideal part of the finite clock expansion converges to the twisted nearest-neighbor cosine weight. -/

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


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census

open Filter Topology

def idealClock (a v₂ : ℝ) :=
  clean (fee h hu hw ρ κ a) (display κ θ v₂)

def cosineTerm (a v₂ : ℝ) (o : Point N) (q : Reach d) :=
  (strengthAt h hu hw a κ q:ℂ) *
    (Complex.cos (θ (spineId s r o) - θ (spineId s r (tip (o,q.val.1))) +
      2*((-((side s r q.val.1:ℝ)*ρ q.val.1):ℝ):ℂ)) - ((κ*v₂/2:ℝ):ℂ)^2)

def landscape (a v₂ : ℝ) :=
  ∑ o, ∑ q, cosineTerm h hu hw ρ κ θ a v₂ o q

include hN in
theorem ideal_sum (a v₂ : ℝ) (o : Point N) (q : Reach d) :
    ∑ k : Note, ideal (fee h hu hw ρ κ a) (display κ θ v₂) (o,q,k) =
    cosineTerm h hu hw ρ κ θ a v₂ o q := by
  have ht (k : Note) :
      ideal (fee h hu hw ρ κ a) (display κ θ v₂) (o,q,k) =
      multiplier h hu hw ρ a κ q k *
        (markValue v₂ κ (θ (spineId s r o)) (firstLetter q.val.2.1 k) *
        markValue v₂ κ (θ (spineId s r (tip (o,q.val.1)))) (lastLetter q.val.2.2 k)) := by
    unfold ideal display
    rw [ends_only hN (fun o => nameOf v₂ κ (θ (spineId s r o))) (by simp [nameOf])]
    rfl
  simp only [ht,multiplier,phaseStep]
  exact note_cosine ..

include hN in
theorem ideal_converges (a v₂ : ℝ) :
    Tendsto (idealClock h hu hw ρ κ θ a v₂) atTop
      (𝓝 (Complex.exp (landscape h hu hw ρ κ θ a v₂))) := by
  have hh := clean_limit (fee h hu hw ρ κ a) (display κ θ v₂)
  rw [Fintype.sum_prod_type] at hh
  simp only [Fintype.sum_prod_type,ideal_sum h hu hw hN] at hh
  exact hh

end Atlas

end Exciton
