module

public import Exciton.ArcSeries

/-! Positive total tilted trace at zero difference angle and propagation of its sign across a compact real segment. -/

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
open Defect Coupled
variable {m n l : ℕ} {ξ z : ℂ}

theorem zero_tag (m k l : ℕ) (u : ℝ) : 0 < monomial m u 0 k l := by
  have he : monomial m u 0 k l = (Real.exp (u*(((k:ℝ)+l)/2-m)):ℂ) := by
    simp [monomial]
  rw [he]
  exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩

theorem trace_tagged (hH : M.IsHermitian) (m : ℕ) (u : ℝ) :
    0 < (tagged Z m u 0 * exp M).trace := by
  rw [Matrix.trace_mul_comm,tag_entries,Matrix.trace]
  refine sum_pos (fun i _ => ?_) univ_nonempty
  rw [diag_apply,mul_diagonal]
  exact mul_pos (exp_positive hH).diag_pos (zero_tag _ _ _ _)

def phaseRoom (ψ : ℂ) := ψ.im = 0 ∧ ‖ψ‖ ≤ 2*Real.pi

theorem room_zero : phaseRoom 0 := by simp [phaseRoom,Real.pi_pos.le]

theorem room_mesh (j : Fin n) : phaseRoom (mesh n j) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt j.isLt)
  refine ⟨real_mesh _ _,?_⟩
  rw [mesh,norm_mul,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num,← mul_div_assoc,div_le_iff₀ hn,mul_comm _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by positivity)

theorem room_positive {f : ℂ → ℂ} (hc : Continuous f)
    (hs : ∀ ψ, phaseRoom ψ → (f ψ).im = 0) (hn : ∀ ψ, phaseRoom ψ → f ψ ≠ 0)
    (h₀ : 0 < (f 0).re) {ψ : ℂ} (hψ : phaseRoom ψ) :
    0 < f ψ := by
  refine Complex.pos_iff.mpr ⟨?_,(hs ψ hψ).symm⟩
  by_contra! he
  let g (x : ℝ) := (f (x*ψ)).re
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) by simpa [g] using And.intro he h₀.le)
  have hp : phaseRoom (x*ψ) := by
    refine ⟨by simp [Complex.mul_im,hψ.1],?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hψ.2
  exact hn _ hp (Complex.ext hz (hs _ hp))

end Embed.Layout

end Exciton
