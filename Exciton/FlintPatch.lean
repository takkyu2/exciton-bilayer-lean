module

public import Exciton.FlintChain

/-! Transport a complete patch with a single weight for all selected times in that patch. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {U β : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {a c : T} {i : ι}
    {θ : R → ℝ} {V : ι → Mat (Fock Z)} {s : Finset T} {F I : Finset ι}
variable (D : Layout T Z U) (u : T → ℝ)

variable {δ ϕ : ι → ℝ}
variable [Fintype Y] [DecidableEq Y] (e : Y ≃ D.Config)

open Clockwork Coupled
variable {E : Type} [Fintype E] [DecidableEq E] {S : Finset E} {l : List E}
    {J J' L L' : Mat (Fock Z × Y)} {A : E → Mat Y} {c₀ : E → ℂ}

omit [Fintype ι] in
theorem patch (hl : Whole l) (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (h₀ : D.Phases G g α 0 δ 0)
    (hp : ∀ i ∈ F, ϕ i = u (G.l i) - u (G.r i))
    (hg : ∀ i ∈ F, ∀ r, α r = i → θ r = u (D.label (g.dst r)) - u (D.label (g.src r)))
    (hj : rotate (joint D u e) J = J') (hL : rotate (joint D u e) L = L')
    (hy : ∀ p, pick S c₀ p • rotate (spin D u ∘ e) (A p) = A p)
    (β t : ℝ) (s r : Finset T) (w : E → ℝ) :
    D.patchTrace G (bundle α g 0) β t s F r J' L' l w A =
      (∏ i ∈ S, c₀ i) * D.patchTrace G (bundle α g θ) β t s F r J L l w A := by
  have ht (p) : pick S c₀ p • rotate (joint D u e) (outerCopy (Fock Z) (A p)) =
      outerCopy (Fock Z) (A p) := by rw [joint_out,← map_smul,hy]
  rw [patchTrace,patchTrace,← mul_div_assoc,Expansion.mixed,Expansion.mixed,mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun I hi => ?_)
  have hh := core D u hr hθ h₀ (mem_powerset.mp hi) hp hg β t
  have hc := ordered_trace hl (show rotate (joint D u e)
      (innerCopy Y (D.contactCore G (bundle α g θ) F I β t) + L) =
      innerCopy Y (D.contactCore G (bundle α g 0) F I β t) + L' by
        rw [map_add,joint_in,hh,hL]) ht w
    (J * innerCopy Y (D.residueAt β (s \ footprint G F) r))
  rw [times,hj,joint_in,residues] at hc
  rw [meanTrace,meanTrace,hc]
  ring

end Exciton.Flint
