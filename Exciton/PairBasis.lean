module

public import Exciton.LaceBoth

/-! One spectator decomposition represents every local matrix and every two-island Hamiltonian. -/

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
variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}
variable {K K' : Change X Y Z} {D : Mat (Fock Y)}
variable {F : Matrix (Both X Y) (Fock Z) ℂ}

theorem pair_basis (hp : Function.Injective (Sum.elim p q)) :
    ∃ V : Fock (Extras p q) → Matrix (Both X Y) (Fock Z) ℂ,
      (∑ r, (V r)ᴴ * V r = 1) ∧
      (∀ r, PairView p q (V r)) ∧
      ∀ {E R : Type} [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
        {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ} {δ : ℝ},
        Proper g → Proper f → Aligned L O' C δ → ∀ U θ r, Together p q g f U C θ (V r) := by
  obtain ⟨N,hn⟩ := reorder_exists X Y
  obtain ⟨P,hp'⟩ := place_exists (splitAtMap hp)
  refine ⟨fun r => twoLayer N * pull P r,?_,?_,?_⟩
  · simpa only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (twoLayer N)ᴴ (twoLayer N),
      hn.double,Matrix.one_mul] using hp'.pull_total
  · intro r
    have hr (t : Finset (Extras p q)) : Reads (Sum.elim p q) (takeRow P t) := hp'.row t
    exact ⟨_,_,two_read hn (hr r.1),two_read hn (hr r.2),by dsimp only; rw [pull_rows,twoLayer,channel_mul]⟩
  intro E R _ _ g f L O' C δ hg hf hc U θ r t
  rw [physical_eq g f U hc,← joined_term]
  have hj := proper_join hg hf C t
  exact (in_order (hn.placed_flow hj U _) (hp'.pull_energy hj U _ r)).sub
    (Through.one.real _)

theorem pair_equal (hp : Function.Injective (Sum.elim p q)) {B' : Mat (Fock Z)}
    {A : Mat (Both X Y)}
    (h : ∀ F, PairView p q F → Through F A B)
    (k : ∀ F, PairView p q F → Through F A B') : B = B' := by
  obtain ⟨V,ht,hp',_⟩ := pair_basis hp
  exact (rebuild ht (fun r => h _ (hp' r))).trans (rebuild ht (fun r => k _ (hp' r))).symm


end Embed

end Exciton
