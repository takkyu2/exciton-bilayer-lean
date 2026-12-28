module

public import Exciton.AxialResponse

/-! Exact potentials on destinations give consistent angles even for oppositely oriented microscopic edges. -/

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
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital
variable {Λ : T → Mat (Fock Z)}
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}
variable {J : ι → Mat (Fock Z)} {ζ : ℂ}
open scoped Kronecker
variable {x₁ x₂ : Z} {u₀ : ℝ}

def LocalAngle (π : Z → T) (g : Net Z R) (θ : R → ℝ) (n : ℕ) :=
  ∀ s : Finset T, s.card < n → ∃ f : T → ℝ, ∀ r, π (g.dst r) ∈ s →
    f (π (g.dst r)) - f (π (g.src r)) = θ r

omit [Fintype T] [Fintype Z] [DecidableEq Z] in
theorem local_patch (h : Crossing π g) (he : LocalAngle π g θ n) :
    ExactPatch h.graph (fun i => θ (exampleEdge i)) n := by
  intro s hs
  obtain ⟨f,hf⟩ := he s hs
  exact ⟨f,fun i hi => hf _ hi⟩

omit [Fintype T] [Fintype Z] [DecidableEq Z] [Fintype R] [Fintype ι] [DecidableEq ι] in
theorem jump_value (hr : Routed π G g α) (f : T → ℝ) (r : R) :
    f (π (g.dst r)) - f (π (g.src r)) =
      (f (G.l (α r)) - f (G.r (α r))) * jumpAt (G.l (α r)) (π (g.dst r)) (π (g.src r)) := by
  obtain ⟨ha,hb⟩ := hr.at_ends (r:=r) rfl
  simp only [Links.ends,mem_insert,mem_singleton] at ha hb
  have hx := hr.unique r
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hx (ha.trans hb.symm)).elim
  · simp [ha,hb,jumpAt,G.proper]
  · simp [ha,hb,jumpAt,G.proper]
  exact (hx (ha.trans hb.symm)).elim

omit [Fintype T] [Fintype Z] [DecidableEq Z] in
theorem local_route (h : Crossing D.label g) (he : LocalAngle D.label g θ n) (hn : 3 ≤ n) :
    D.RouteAngle h.graph (group D.label g) g θ (fun i => θ (exampleEdge i)) := by
  intro r
  let i := group D.label g r
  let s := ({D.label (g.dst r),h.graph.l i} : Finset T)
  have hs : s.card < n := by
    have := card_insert_le (D.label (g.dst r)) ({h.graph.l i} : Finset T)
    rw [card_singleton] at this
    exact lt_of_le_of_lt this (by omega)
  obtain ⟨f,hf⟩ := he s hs
  have ha := hf r (by simp [s])
  have hb := hf (exampleEdge i) (show h.graph.l i ∈ s by simp [s])
  exact ha.symm.trans ((jump_value h.all f r).trans (congrArg (· * _) hb))

end Layout


end Embed

end Exciton
