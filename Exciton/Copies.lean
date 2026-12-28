module

public import Exciton.PairAt
public import Exciton.SpectatorBasis

/-! Exact copies of the two-component Hamiltonian, one for each configuration of spectator sites. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {J : Type} [Fintype J] [DecidableEq J]
    {W : Matrix (Both X Y) (Fock Z) ℂ}

abbrev Extras (p : X → Z) (q : Y → Z) := Rest (Sum.elim p q)

def Together (p : X → Z) (q : Y → Z) (g : Net X E) (f : Net Y R) (U : ℝ)
    (C : Matrix X Y ℂ) (θ : ℝ) (W : Matrix (Both X Y) (Fock Z) ℂ) :=
  ∀ t : ℝ, Through W (coupled g f U C (phase θ) t)
    (isolated p g U + isolated q f U + t • matrixLink p q C θ)

theorem together (hp : Function.Injective (Sum.elim p q)) (hg : Proper g) (hf : Proper f)
    (hc : Aligned L O' C δ) (U θ : ℝ) :
    ∃ V : Fock (Extras p q) → Matrix (Both X Y) (Fock Z) ℂ,
      (∀ r, V r * (V r)ᴴ = 1) ∧ (∑ r, (V r)ᴴ * V r = 1) ∧
      ∀ r, Together p q g f U C θ (V r) := by
  obtain ⟨N,hn⟩ := reorder_exists X Y
  obtain ⟨P,hp'⟩ := place_exists (splitAtMap hp)
  refine ⟨fun r => twoLayer N * pull P r,?_,?_,?_⟩
  · intro r
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pull P r),
      hp'.pull_unit,Matrix.one_mul,hn.both]
  · simpa only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (twoLayer N)ᴴ (twoLayer N),
      hn.double,Matrix.one_mul] using hp'.pull_total
  intro r t
  rw [physical_eq g f U hc,← joined_term]
  have hj := proper_join hg hf C t
  exact (in_order (hn.placed_flow hj U _) (hp'.pull_energy hj U _ r)).sub
    (Through.one.real _)

namespace Together
variable (h : Together p q g f U C θ W)
include h

theorem zero : Through W (unionH g f U) (isolated p g U + isolated q f U) := by
  simpa only [coupled,zero_smul,add_zero] using h 0

theorem hop : Through W (threaded C (phase θ)) (matrixLink p q C θ) := by
  simpa only [coupled,one_smul,add_sub_cancel_left] using (h 1).sub h.zero

end Together


end Embed

end Exciton
