module

public import Exciton.ScreenUnits

/-! Reality of the trace on the real axis with an arbitrary charge difference angle. -/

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

theorem inter_monomial (m k p : ℕ) (u : ℝ) {ψ : ℂ} (hψ : ψ.im = 0) :
    conj (monomial m u ψ p k) = monomial m u ψ k p := by
  simp only [monomial,map_mul,← Complex.exp_conj,map_sub,map_div₀,map_add,map_natCast,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I,Complex.conj_eq_iff_im.mpr hψ]
  congr 2 <;> ring

theorem inter_tag (Z : Type) [Fintype Z] [DecidableEq Z]
    (m : ℕ) (u : ℝ) {ψ : ℂ} (hψ : ψ.im = 0) :
    interchange Z (tagged Z m u ψ)ᴴ = tagged Z m u ψ := by
  ext i j
  rw [interchange_at,tag_entries,conjTranspose_apply,diagonal_apply,diagonal_apply]
  by_cases he : i = j
  · subst j
    simp only [ite_true,Complex.star_def]
    exact inter_monomial _ _ _ _ hψ
  have hh : j.swap ≠ i.swap := fun h => he (Prod.swap_injective h.symm)
  simp [he,hh]

omit [DecidableEq T] in
theorem source_thermal (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ) (z z' : ℂ) :
    Commute (populationSource Z z z') (D.thermal (bundle α g θ) β t) :=
  ((Commute.sum_right _ _ _ fun _ _ => D.source_island _ z z').add_right
    ((Commute.sum_right _ _ _ fun i _ => source_link α g θ i z z').smul_right t)).smul_right _

omit [DecidableEq T] in
theorem heat_real (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ)
    (ha : M.IsHermitian) (he : interchange Z M = M) (m : ℕ) (u : ℝ) {ψ : ℂ} (hψ : ψ.im = 0) :
    (M * tagged Z m u ψ * exp (D.thermal (bundle α g θ) β t)).trace.im = 0 := by
  let H := D.thermal (bundle α g θ) β t
  have hh : interchange Z (exp H)ᴴ = exp H := by
    rw [(exp_positive (D.thermal_adj (bundle_adj α g θ) β t)).isHermitian.eq]
    exact (Desk.pull_exp _ H).trans (congrArg exp (D.inter_thermal α g θ β t))
  have hc : Commute (tagged Z m u ψ) (exp H) :=
    ((D.source_thermal α g θ β t _ _).exp_left.exp_right).smul_left _
  rw [← Complex.conj_eq_iff_im,← Complex.star_def,← trace_conjTranspose,
    ← interchange_trace,conjTranspose_mul,conjTranspose_mul,ha.eq,map_mul,map_mul,he,
    inter_tag Z m u hψ,hh,← Matrix.mul_assoc,← hc.eq,Matrix.trace_mul_comm _ M,Matrix.mul_assoc]

end Embed.Layout

end Exciton
