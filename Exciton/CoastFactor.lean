module

public import Exciton.CoastPatch
public import Exciton.CoastChange

/-! The full local clock factor splits without duplicating a boundary jump. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Desk Filter Topology Partitioned Clockwork Coupled
open scoped Kronecker
variable {O E : Type} [Fintype O] [DecidableEq O] {X : O → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    [Fintype E] [DecidableEq E] {n : ℕ} {l : List E} {Q : Finset O}
    {J₁ L : Mat (Fock Z × Word X)} {P W : ∀ i, Mat (X i)}
    {A : E → ∀ i, Mat (X i)}
variable {s' r' : Finset T} {F' I' : Finset ι}
variable {J₂ L₂ : Mat (Fock Z × Word X)} {Q' : Finset O}

set_option maxHeartbeats 600000 in
omit [Fintype ι] in
theorem run_union (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hd : Disjoint s s') (hq : Disjoint Q Q')
    (hs : footprint G F ⊆ s) (hs' : footprint G F' ⊆ s')
    (hR : r ⊆ s) (hR' : r' ⊆ s')
    (hj : Tied D.label s X Q J₁) (hl : Tied D.label s X Q L)
    (hj' : Tied D.label s' X Q' J₂) (hl' : Tied D.label s' X Q' L₂)
    (P : ∀ i, Mat (X i)) (A : E → ∀ i, Mat (X i))
    (l : List E) (S : Finset (Beats E n)) (β t : ℝ) :
    D.patchRun G (bundle α g θ) β t (s ∪ s') (F ∪ F') (r ∪ r') (Q ∪ Q')
        (J₁*J₂) (L+L₂) P A l S =
    D.patchRun G (bundle α g θ) β t s F r Q J₁ L P A l S *
      D.patchRun G (bundle α g θ) β t s' F' r' Q' J₂ L₂ P A l S := by
  have hv : volume X (Q ∪ Q') = volume X Q * volume X Q' := prod_union hq
  have he : onsite (Q ∪ Q') P = onsite Q P + onsite Q' P := sum_union hq
  rw [patchRun,patchRun,patchRun,hv,he,map_add,add_add_add_comm,
    D.patch_union hr hθ hd hq hs hs' hR hR' hj (hl.add (onsite_based Q P)) hj'
      (hl'.add (onsite_based Q' P)) _ _ (Partitioned.selected A S)]
  ring

omit [Fintype ι] [∀ i, Nonempty (X i)] [Fintype T] in
theorem run_invariant (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (Q : Finset O)
    (J L : Mat (Fock Z × Word X)) (P : ∀ i, Mat (X i))
    (A : E → ∀ i, Mat (X i)) (l : List E) {S T' : Finset (Beats E n)}
    (he : ∀ p : Beats E n, ∀ i ∈ Q, A p.2 i ≠ 1 → (p ∈ S ↔ p ∈ T')) :
    D.patchRun G V β t s F r Q J L P A l S =
      D.patchRun G V β t s F r Q J L P A l T' := by
  have hh (p) : Partitioned.slice Q (Partitioned.selected A S p) =
      Partitioned.slice Q (Partitioned.selected A T' p) := by
    unfold Partitioned.slice
    apply congrArg tensor
    funext i
    by_cases hi : i ∈ Q
    · by_cases ha : A p.2 i = 1
      · simp [Partitioned.selected,pick,ha]
      simp [Partitioned.selected,pick,he p i hi ha]
    simp [hi]
  simp only [patchRun,hh]

end Embed.Layout

end Exciton
