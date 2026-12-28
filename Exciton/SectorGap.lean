module

public import Exciton.FieldTilt
public import Exciton.WallLimit

/-! A tilt argument entirely on the full Fock space returns a lower bound for the physical sector energies. -/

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

open Filter
variable {a₀ ξ : ℝ}

theorem tilt_floor (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (he : 0 ≤ τ)
    (h : Small γ (inflation b ((radius (Cascade.span d))^2) (τ*(γ/2))) C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν)
    (hw₀ : radius (Cascade.span d) ≤ Real.exp (τ*(γ/2)))
    (hc : τ * excess K (ν+|μ|) γ C t ≤ Expansion.cost (Cascade.span d)) (m : ℕ) :
    D.floorAt α g t (taxBoth m ν 0) ≤ D.floorAt α g t (taxBoth m ν μ) := by
  obtain ⟨ψ,hψ,hE⟩ := choose_ground
    (D.taxed_self (bundle_adj α g 0) t (taxBoth m ν μ))
  have hz := D.neutral_window hr hd hb hw hg he h hK
    (add_nonneg hν (abs_nonneg μ)) (taxBoth_shift m hν μ) hw₀ hc hE
    (by rw [floorAt,sub_self,mul_zero]; norm_num)
  change _ = D.floorAt α g t (taxBoth m ν μ) • ψ at hE
  rw [D.tilted_tax α g t m ν μ,Matrix.sub_mulVec,Matrix.smul_mulVec,hz,smul_zero,sub_zero] at hE
  exact minimum_le (D.taxed_self (bundle_adj α g 0) t (taxBoth m ν 0)) hψ hE

theorem sector_gap [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (he : 0 ≤ τ)
    (h : Small γ (inflation b ((radius (Cascade.span d))^2) (τ*(γ/2))) C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν)
    (hw₀ : radius (Cascade.span d) ≤ Real.exp (τ*(γ/2)))
    (hc : τ * excess K (ν+|μ|) γ C t ≤ Expansion.cost (Cascade.span d))
    (ht : |t| ≤ weakRadius p K γ b d) (hm : D.margin m p) (hs : slopePart p K d γ b t < ν)
    (hn : n ≤ Fintype.card Z) (hk : k ≤ Fintype.card Z) :
    μ*((n:ℝ)-k) - ν*(|(n:ℝ)-m| + |(k:ℝ)-m|) ≤
      centeredCost (D.assemble g t) m n k U := by
  have h₁ := D.wall_limit hr hd hb hw hg hK ht hm hs
  have h₂ := D.tilt_floor hr hd hb hw hg he h hK hν hw₀ hc m
  have h₃ := D.physical_floor hr.proper α t (taxBoth m ν μ) hn hk
  rw [taxBoth] at h₃
  rw [centeredCost]
  linarith only [h₁,h₂,h₃]

end Layout

end Embed

end Exciton
