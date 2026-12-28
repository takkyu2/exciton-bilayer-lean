module

public import Exciton.AttemptSum
public import Exciton.Spare

/-! Volume-independent ratios for all neighboring spin sectors directed towards the specified charge. -/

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

def ratioAt (L K : ℕ) (x b γ : ℝ) (d : ℕ) :=
  (L:ℝ) * (K+1:ℝ) * Real.exp ((L:ℝ) * (K+1:ℝ) * loadAt x b γ d)

theorem step_bound [Nonempty T] (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hg : D.uniform γ) (hd : G.Degree d) (hw : Bound α g b) (x : ℝ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hl : ∀ u ∈ D.selected m, Fintype.card T ≤ L * D.chances m k u) :
    D.spinZ m (D.network G g α δ ϕ) x ≤
      ratioAt L K x b γ d * D.spinZ k (D.network G g α δ ϕ) x := by
  have hc : 0 ≤ loadAt x b γ d := by have := hg.1; unfold loadAt; positivity
  rw [← D.gain_trace h hθ,← D.gain_trace h hθ]
  exact cancel_choices (V:=(Fintype.card T:ℝ)) (L:=(L:ℝ)) (B:=(K+1:ℝ)) (by positivity) hc
    (by positivity) (by positivity)
    (D.options_ge (D.gain_adj G (bundle_adj α g θ) _ _) hl)
    (D.options_le h hg hd hw θ x _ hK m k)

theorem spinZ_ge (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (m : ℕ) (x : ℝ) : 0 ≤ D.spinZ m (D.network G g α δ ϕ) x := by
  rw [← D.gain_trace h hθ]
  exact mass_ge (D.low_cut m) (D.gain_adj G (bundle_adj α g θ) _ _)

theorem neighbor [Nonempty T] (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hg : D.uniform γ) (hd : G.Degree d) (hw : Bound α g b) (x : ℝ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hm : D.margin m p) :
    let Z' := fun n => D.spinZ n (D.network G g α δ ϕ) x
    let r := ratioAt (p*(K+1)) K x b γ d
    (∀ n, m ≤ n → Z' (n+1) ≤ r * Z' n) ∧ (∀ n, n < m → Z' n ≤ r * Z' (n+1)) :=
  ⟨fun _ he => D.step_bound h hθ hg hd hw x hK (D.spare_down hK hm he),
   fun _ he => D.step_bound h hθ hg hd hw x hK (D.spare_up hK hm he)⟩

end Layout

end Embed

end Exciton
