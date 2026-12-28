module

public import Exciton.SpinTransfer
public import Exciton.UniformPressure

/-! The explicit Hamiltonian on occupation labels acts on the physical low space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}

structure Phases (G : Links T ι) (g : Net Z R) (α : R → ι) (θ : R → ℝ)
    (δ ϕ : ι → ℝ) : Prop where
  color : ∀ i, UniformColor (D.p₁ G i) (D.p₂ G i) g α i
    (D.piece (G.l i)).left (D.piece (G.r i)).left (δ i)
  phase : ∀ i, UniformPhase (D.p₁ G i) (D.p₂ G i) g α i θ (ϕ i)

def network (G : Links T ι) (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ) :=
  ∑ i, D.paired (G.l i) (G.r i) (D.spinMatrix G g α i (δ i) (ϕ i))

def corrected (G : Links T ι) (V : ι → Mat (Fock Z)) (t c : ℝ) :=
  c • D.total + t^2 • ∑ i, D.second G V i

theorem cluster_action (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ) :
    D.MovesAs (∑ i, D.second G (bundle α g θ) i) (D.network G g α δ ϕ) := by
  apply MovesAs.sum
  intro i
  rw [D.site_form h (hθ.color i) (hθ.phase i)]
  exact D.paired_action (G.proper i) _

theorem corrected_action (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (t c : ℝ) :
    D.MovesAs (D.corrected G (bundle α g θ) t c) (t^2 • D.network G g α δ ϕ) := by
  intro u v
  rw [corrected,Matrix.add_mul,Matrix.smul_mul,D.total_low,smul_zero,zero_add]
  exact ((D.cluster_action h hθ).scale (t^2)) u v

omit [DecidableEq T] [DecidableEq Z] [Fintype Z] in
theorem automatic : D.uniform (thresholdOf D.piece) :=
  ⟨threshold_pos _,threshold_le _⟩

end Layout


end Embed

end Exciton
