module

public import Exciton.WeaveLocal

/-! Exact clock expansion of a joint Fock and spin trace with an arbitrary local correction. -/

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

def patchRun (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (Q : Finset O)
    (J L : Mat (Fock Z × Word X)) (P : ∀ i, Mat (X i))
    (A : E → ∀ i, Mat (X i)) (l : List E) (S : Finset (Beats E n)) :=
  volume X Q * D.patchTrace G V β t s F r J (L + outerCopy (Fock Z) (onsite Q P))
    (rounds l n) (fun _ => stride E n) (fun p => Partitioned.slice Q (Partitioned.selected A S p))

def patchSeries (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (Q : Finset O)
    (J L : Mat (Fock Z × Word X)) (P W : ∀ i, Mat (X i))
    (A : E → ∀ i, Mat (X i)) (c : E → ℂ) (l : List E) (n : ℕ) :=
  ∑ S : Finset (Beats E n), Clockwork.bill c S *
    (D.patchRun G V β t s F r Q J L P A l S * traceOutside Q P W A l S)

omit [Fintype ι] [∀ i, Nonempty (X i)] [Fintype T] in
theorem patch_series_eq (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (Q : Finset O)
    (J L : Mat (Fock Z × Word X)) (P W : ∀ i, Mat (X i))
    (A : E → ∀ i, Mat (X i)) (c : E → ℂ) (l : List E) (n : ℕ) :
    D.patchSeries G V β t s F r Q J L P W A c l n =
      Expansion.mixed (fun I => ∑ S : Finset (Beats E n), Clockwork.bill c S *
        (traceInside Q (innerCopy (Word X) (D.contactCore G V F I β t) + L)
          (J * innerCopy (Word X) (D.residueAt β (s \ footprint G F) r)) P A l S *
          (volume X Q * traceOutside Q P W A l S))) F / meanTrace (D.force s) := by
  simp only [patchSeries,patchRun,patchTrace,Expansion.mixed,traceInside,
    sum_div,sum_mul,mul_sum,add_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun S _ => by ring

omit [Fintype ι] [Fintype T] in
theorem patch_series_limit [Nonempty E] (hr : Routed D.label G g α)
    (hθ : D.Phases G g α θ δ ϕ) (hs : footprint G F ⊆ s) (hR : r ⊆ s)
    (hj : Tied D.label s X Q J₁) (hl : Tied D.label s X Q L)
    (P W : ∀ i, Mat (X i)) (A : E → ∀ i, Mat (X i)) (c : E → ℂ)
    (hl' : Whole l) (β t : ℝ) :
    Tendsto (D.patchSeries G (bundle α g θ) β t s F r Q J₁ L P W A c l) atTop
      (𝓝 (D.jointTrace G (bundle α g θ) s F r β t
        (J₁ * outerCopy (Fock Z) (Partitioned.slice Qᶜ W)) L
          (sumLocal P + ∑ i, c i • tensor (A i)) / meanTrace (D.force s))) := by
  refine Tendsto.congr' (Eventually.of_forall fun n =>
    (D.patch_series_eq G (bundle α g θ) β t s F r Q J₁ L P W A c l n).symm) ?_
  unfold jointTrace
  apply Tendsto.div_const
  unfold Expansion.mixed
  refine tendsto_finsetSum _ fun I hi => Tendsto.const_mul _ ?_
  have hc := (Tied.inside (B:=Q) (X:=X) (D.core_based hr hθ hs (mem_powerset.mp hi) β t)).add hl
  have hn := hj.times (Tied.inside (D.residue_based (u:=footprint G F) hR β))
  simp only [← rotation_local hc hn P W A c hl']
  rw [Matrix.mul_assoc J₁, ← (cross_legs _ _).eq,← Matrix.mul_assoc, map_add,
    add_right_comm _ _ L,← add_assoc]
  exact rotate_to_trace _ _ _ _ hl'

end Embed.Layout

end Exciton
