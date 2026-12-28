module

public import Exciton.WaveUnits

/-! The two-component spin operator is expressed in common physical matrix units. -/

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
variable {F ι : Type} [Fintype F] [DecidableEq ι]
    {u : Net Z F} {i : ι} {α : F → ι} {ψ : F → ℝ}

def pairForm (hp : Function.Injective p) (hq : Function.Injective q)
    (h : Connected g U) (k : Connected f U) {L : Finset X} {O' : Finset Y}
    (H : Mat (Magnet.Band L × Magnet.Band O')) :=
  ∑ i, ∑ j, H i j • (ship hp (atom h i.1 j.1) * ship hq (atom k i.2 j.2))

theorem PairView.forms {W : Matrix (Both X Y) (Fock Z) ℂ} (hw : PairView p q W)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (h : Connected g U) (k : Connected f U) (H : Mat (Magnet.Band L × Magnet.Band O')) :
    Through W (productFrame h k L O' * H * (productFrame h k L O')ᴴ)
      (pairForm hp hq h k H) := by
  rw [unit_expansion,pairForm]
  refine Through.sum _ fun i _ => Through.sum _ fun j _ => ?_
  rw [atom_lace]
  exact (hw.takes hp hq ((atom_matched _ _ _).compatible (atom_matched _ _ _))).smul _

theorem joint_form (hp : Function.Injective p) (hq : Function.Injective q)
    (he : Function.Injective (Sum.elim p q))
    (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card)
    (hc : UniformColor p q u α i L O' δ) (hm : UniformPhase p q u α i ψ θ)
    (hv : Covered p q u α i) {P : Mat (Fock Z)}
    (hh : Well (isolated p g U + isolated q f U) P γ) :
    -(P * bundle α u ψ i * green hh.adj * bundle α u ψ i * P) =
      pairForm hp hq h k (phasedLaw h k L O' (entries p q u α i) δ (phase θ)) := by
  obtain ⟨V,ht,hv',hs'⟩ := pair_basis he
  rw [← hv.to_matrix he hm]
  have hy' := rebuild ht fun r =>
    (hs' h.proper k.proper hc.aligned U θ r).spin h hs hx k ks hy hc.aligned hh
  exact hy'.trans (rebuild ht fun r => (hv' r).forms hp hq h k _).symm


end Embed

end Exciton
