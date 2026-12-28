module

public import Exciton.CoastCore

/-! The mixed test for disjoint neighborhoods factors after any ordered set of insertions. -/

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

set_option maxHeartbeats 700000 in
omit [Fintype E] [DecidableEq E] [Fintype ι] in
theorem patch_union (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hd : Disjoint s s') (hq : Disjoint Q Q')
    (hs : footprint G F ⊆ s) (hs' : footprint G F' ⊆ s')
    (hR : r ⊆ s) (hR' : r' ⊆ s')
    (hj : Tied D.label s X Q J₁) (hl : Tied D.label s X Q L)
    (hj' : Tied D.label s' X Q' J₂) (hl' : Tied D.label s' X Q' L₂)
    (l : List E) (u : E → ℝ) (A : E → ∀ i, Mat (X i)) (β t : ℝ) :
    D.patchTrace G (bundle α g θ) β t (s ∪ s') (F ∪ F') (r ∪ r') (J₁*J₂)
      (L+L₂) l u (fun a => Partitioned.slice (Q ∪ Q') (A a)) =
    D.patchTrace G (bundle α g θ) β t s F r J₁ L l u
        (fun a => Partitioned.slice Q (A a)) *
      D.patchTrace G (bundle α g θ) β t s' F' r' J₂ L₂ l u
        (fun a => Partitioned.slice Q' (A a)) := by
  rw [patchTrace,patchTrace,patchTrace,D.force_factor hd,div_mul_div_comm]
  refine congrArg (· / _) (mixed_factors (footprint_disjoint hd hs hs') ?_)
  intro I hi I' hi'
  have h₁ := (Tied.inside (B:=Q) (X:=X) (D.core_based hr hθ hs hi β t)).add hl
  have h₂ := (Tied.inside (B:=Q') (X:=X) (D.core_based hr hθ hs' hi' β t)).add hl'
  have hm := Tied.inside (B:=Q) (X:=X) (D.residue_based (u:=footprint G F) hR β)
  have hn := Tied.inside (B:=Q') (X:=X) (D.residue_based (u:=footprint G F') hR' β)
  have he (M N : Mat (Fock Z)) : innerCopy (Word X) (M*N) =
      innerCopy (Word X) M * innerCopy (Word X) N := map_mul (firstLeg (Word X)) M N
  rw [D.core_union hd hs hs' hi hi',map_add,add_add_add_comm,
    D.residue_union hd hs hs' hR hR',he,← Matrix.mul_assoc,
    Matrix.mul_assoc J₁ J₂,(hj'.commute hm hd.symm hq.symm).eq,
    ← Matrix.mul_assoc J₁,Matrix.mul_assoc (J₁ * innerCopy _ _)]
  have hx (a) : outerCopy (Fock Z) (Partitioned.slice (Q ∪ Q') (A a)) =
      outerCopy (Fock Z) (Partitioned.slice Q (A a)) * outerCopy (Fock Z) (Partitioned.slice Q' (A a)) := by
    rw [slice_union hq,Partitioned.spin_mul]
  simp only [hx]
  exact Tied.separate (l:=l) hd hq h₁ h₂ (hj.times hm) (hj'.times hn)
    (fun a _ => slice_based Q (A a)) (fun a _ => slice_based Q' (A a)) u

end Embed.Layout

end Exciton
