module

public import Exciton.SignalCancel
public import Exciton.WitnessExp

/-! A uniform charge-neutral window at the bottom of a microscopic assembly, with a Lipschitz number field. -/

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

variable {q : Finset T}

open Cascade
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₁ j₂ : Fin n}

variable {ψ : Fock Z → ℂ} {E : ℝ}

theorem charge_signal (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (he : 0 ≤ τ)
    (h : Small γ (inflation b ((radius (Cascade.span d))^2) (τ*(γ/2))) C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hw₀ : radius (Cascade.span d) ≤ Real.exp (τ*(γ/2)))
    (hc : τ * excess K ν γ C t ≤ Expansion.cost (Cascade.span d))
    (ℓ : Mat (Fock Z) →L[ℂ] ℂ) (n : ℕ) :
    ‖ℓ (D.regionQ univ * (D.layer G α g τ t f (mask univ))^(n+1))‖ ≤
      ↑(n+1:ℕ) * Fintype.card T * (9 * (‖ℓ‖ * ∑ a, ‖D.localQ a‖) / 2^(n+1)) :=
  signal_bound hd (D.tame_layer hr hd hb hw hg he h hK hν hf hw₀ hc) n
    (fun o s ho => D.signal_off hr o s ho τ t f)
    (fun S o _ hn A hA => D.signal_zero hr S o hn A hA τ t f) ℓ

theorem neutral_window (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (he : 0 ≤ τ)
    (h : Small γ (inflation b ((radius (Cascade.span d))^2) (τ*(γ/2))) C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hw₀ : radius (Cascade.span d) ≤ Real.exp (τ*(γ/2)))
    (hc : τ * excess K ν γ C t ≤ Expansion.cost (Cascade.span d))
    (heig : D.taxed (bundle α g 0) t f *ᵥ ψ = E • ψ)
    (hE : τ * (E - D.floorAt α g t f) < 1/2) :
    D.regionQ univ *ᵥ ψ = 0 := by
  have hv : D.layer G α g τ t f (mask univ) *ᵥ ψ =
      Real.exp (τ*(D.floorAt α g t f - E)) • ψ := by
    rw [D.layer_full]
    exact normalized_vec heig τ _
  have hpos := Real.add_one_le_exp (τ*(D.floorAt α g t f - E))
  apply Cascade.spectrum hv (by linarith only [hE,hpos])
  intro ℓ
  refine ⟨Fintype.card T * (9 * (‖ℓ‖ * ∑ a, ‖D.localQ a‖)),?_⟩
  rintro (_|n) hn
  · omega
  exact (D.charge_signal hr hd hb hw hg he h hK hν hf hw₀ hc ℓ n).trans_eq (by ring)

end Layout

end Embed

end Exciton
