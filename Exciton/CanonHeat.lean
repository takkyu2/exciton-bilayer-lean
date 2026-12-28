module

public import Exciton.CanonFrame

/-! The finite-hopping heat matrix on the microscopic canonical sector and its fixed-sum spin trace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {V : Major X Y} {δ β b t θ : ℝ} {r : ℕ}

def sectorKernel (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (δ θ b : ℝ) (V : Major X Y) (r : ℕ) : Mat (Sector (X ⊕ Y) r) :=
  canonicalFrame h k L O' V r * exp ((-b) • phasedLaw h k L O' C δ (phase θ)) *
    (canonicalFrame h k L O' V r)ᴴ

set_option maxHeartbeats 800000 in
theorem canonical_contact (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card)
    (hc : Aligned L O' C δ) (hv : Reorder V)
    (ht : |t| ≤ localRadius h k L O' C (phase θ)) (hβ : 0 < β) (hb : 0 < b) (he : β*t^2 = b)
    (r : ℕ) :
    ‖Real.exp (β * reference g f U) •
        heat (joinedNet g f C t) r U β (across θ) (-(across θ)) -
      sectorKernel h k L O' C δ θ b V r‖ ≤ localSlope h k L O' C (phase θ) b * |t| := by
  have ht' := (compress_norm (hv.enter_unit r) _).trans
    (thermal_contact h hs hx k ks hy hc (phase_ne θ) ht hβ hb he)
  rw [Matrix.mul_sub,Matrix.sub_mul,hv.thermal h.proper k.proper hc] at ht'
  simp only [sectorKernel,canonicalFrame,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using ht'

def spinZ (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (δ θ b : ℝ) (r : ℕ) :=
  (totaling L O' r * exp ((-b) • phasedLaw h k L O' C δ (phase θ))).trace

theorem sector_trace (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card) (hv : Reorder V)
    (C : Matrix X Y ℂ) (δ θ b : ℝ) (r : ℕ) :
    (sectorKernel h k L O' C δ θ b V r).trace = spinZ h k L O' C δ θ b r := by
  rw [sectorKernel,trace_mul_cycle,spinZ,hv.canonical h hs hx k ks hy]


end Virtual

end Exciton
