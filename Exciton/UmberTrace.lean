module

public import Exciton.UmberUnits
public import Exciton.NacreReflect

/-! Charge imbalance is unchanged by combining entrywise conjugation with the exchange of the factors. -/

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
open Defect Coupled Desk
open scoped Kronecker
variable {a c : T} {x y : Z}

theorem bar_tag (Z : Type) [Fintype Z] [DecidableEq Z]
    (m : ℕ) (u : ℂ) {ψ : ℂ} (hψ : ψ.im = 0) :
    interchange Z (bar (tagged Z m u ψ)) = tagged Z m (conj u) ψ := by
  have he : bar (tagged Z m u ψ) = (tagged Z m u ψ)ᴴ := by
    rw [tag_entries]
    ext i j
    by_cases h : i = j
    · simp [h]
    simp [h,Ne.symm h]
  rw [he,reflect_tag _ _ _ hψ]

omit [DecidableEq T] in
theorem bar_heat (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ)
    (he : interchange Z (bar M) = bar M) (m : ℕ) (u : ℂ) {ψ : ℂ} (hψ : ψ.im = 0) :
    conj (M * tagged Z m u ψ * exp (D.thermal (bundle α g θ) β t)).trace =
      (bar M * tagged Z m (conj u) ψ * exp (D.thermal (bundle α g (-θ)) β t)).trace := by
  rw [← bar_trace,bar_mul,bar_mul,bar_exp,D.bar_thermal,← interchange_trace,map_mul,map_mul,he,
    bar_tag _ _ _ hψ,interchange,pull_exp]
  rw [← show interchange Z = Desk.pull (Equiv.prodComm (Finset Z) (Finset Z)) from rfl,
    D.inter_thermal]

end Embed.Layout

end Exciton
