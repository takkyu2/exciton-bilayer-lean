module

public import Exciton.ScreenReal

/-! Schwarz reflection of the trace at a fixed real difference phase. -/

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

theorem reflect_monomial (m k p : ℕ) (u : ℂ) {ψ : ℂ} (hψ : ψ.im = 0) :
    conj (monomial m u ψ p k) = monomial m (conj u) ψ k p := by
  simp only [monomial,map_mul,← Complex.exp_conj,map_sub,map_div₀,map_add,map_natCast,map_ofNat,
    Complex.conj_I,Complex.conj_eq_iff_im.mpr hψ]
  congr 2 <;> ring

theorem reflect_tag (Z : Type) [Fintype Z] [DecidableEq Z]
    (m : ℕ) (u : ℂ) {ψ : ℂ} (hψ : ψ.im = 0) :
    interchange Z (tagged Z m u ψ)ᴴ = tagged Z m (conj u) ψ := by
  ext i j
  rw [interchange_at,tag_entries,tag_entries,conjTranspose_apply,diagonal_apply,diagonal_apply]
  by_cases he : i = j
  · subst j
    simp only [ite_true,Complex.star_def]
    exact reflect_monomial _ _ _ _ hψ
  have hh : j.swap ≠ i.swap := fun h => he (Prod.swap_injective h.symm)
  simp [he,hh]

omit [DecidableEq T] in
theorem heat_reflect (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ)
    (ha : M.IsHermitian) (he : interchange Z M = M) (m : ℕ) (u : ℂ) {ψ : ℂ} (hψ : ψ.im = 0) :
    conj (M * tagged Z m u ψ * exp (D.thermal (bundle α g θ) β t)).trace =
      (M * tagged Z m (conj u) ψ * exp (D.thermal (bundle α g θ) β t)).trace := by
  let H := D.thermal (bundle α g θ) β t
  have hh : interchange Z (exp H)ᴴ = exp H := by
    rw [(exp_positive (D.thermal_adj (bundle_adj α g θ) β t)).isHermitian.eq]
    exact (Desk.pull_exp _ H).trans (congrArg exp (D.inter_thermal α g θ β t))
  have hc : Commute (tagged Z m (conj u) ψ) (exp H) :=
    ((D.source_thermal α g θ β t _ _).exp_left.exp_right).smul_left _
  rw [← Complex.star_def,← trace_conjTranspose,
    ← interchange_trace,conjTranspose_mul,conjTranspose_mul,ha.eq,map_mul,map_mul,he,
    reflect_tag Z m u hψ,hh,← Matrix.mul_assoc,← hc.eq,Matrix.trace_mul_comm _ M,Matrix.mul_assoc]
  rfl

end Embed.Layout

end Exciton
