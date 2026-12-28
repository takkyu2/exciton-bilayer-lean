module

public import Exciton.CrestOrder
public import Exciton.TrailLift
public import Exciton.VaultCost

/-! A single extension formula for every source, preserving exactness and periodicity. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

namespace Trails
open Spread Knots
variable {i j o : Point N} {n k : ℕ} {e f : Edge N}
    {p : (Edge N → ℝ) → ℝ} {z u v : ℝ}

variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η M : ℝ} {A : Edge N → ℝ}

def portion (G : ℂ → (Point N → ℝ) → ℝ) (x : ℝ) (i : Point N) (k : ℕ) :=
  transfer (withLayer G distance i (pre (Point N) i) k x) i k

def last (N : ι → ℕ) [∀ i, NeZero (N i)] := depth (I:=Point N) distance

def spread (G : ℂ → (Point N → ℝ) → ℝ) (x : ℝ) (A : Edge N → ℝ) :=
  G x 0 + ∑ i, ∑ k ∈ range (last N+1), portion G x i k A

theorem widen (hc : 0 ≤ c) (hr : Rigid (G ξ))
    (hb : ∀ i k, SmallPiece distance i k c (withLayer G distance i (pre (Point N) i) k ξ)) :
    Extends c (G ξ) (spread G ξ) := by
  constructor
  · intro t
    unfold spread portion
    simp_rw [fun i k => transfer_slope (hb i k) t]
    exact (fixed_order hr distance t).symm
  · intro A e
    unfold spread portion
    simp_rw [fun i k => transfer_shift (hb i k) A e]
  have hf (i : Point N) (k : ℕ) : FlatBound (portion G ξ i k) (budget c i k) :=
    transfer_flat hc (hb i k)
  have hg (i : Point N) := FlatBound.sum (range (last N+1)) (hf i)
  exact ((FlatBound.sum univ hg).bound (sum_budget hc _)).const_add _

end Trails

end Torus

end Exciton
