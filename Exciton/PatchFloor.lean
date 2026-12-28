module

public import Exciton.LocalBottom

/-! Uniform spectral cost, including on non-Hermitian deformations of the contacts. -/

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

open Filter

theorem patch_floor (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hg : D.uniform γ) (h : Small γ b C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g 0 i) :
    (D.floorAt α g t f - s.card * excess K ν γ C t) • (1:Mat (Fock Z)) +
      (γ/2) • D.faultsAt s ≤ symmPart (D.taxed V t f) := by
  let M := symmPart (D.taxed V t f) - (γ/2) • D.faultsAt s
  have hM : M.IsHermitian := by
    apply IsHermitian.sub (by simp [IsHermitian,symmPart,add_comm])
    refine IsHermitian.smul ?_ (by simp [IsSelfAdjoint])
    exact (Matrix.nonneg_iff_posSemidef.mp (D.faultsAt_ge s)).isHermitian
  have ht := rate_le (a:=0) (b:=s.card * excess K ν γ C t) hM
    (D.taxed_self (bundle_adj α g 0) t f)
    (by positivity : 0 < ((4:ℝ)^K)^s.card) (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with β hβ
      rw [mul_zero,Real.exp_zero,one_mul]
      exact D.high_time hr hd hb hv hz hg h hK hν hf hx hβ)
  rw [sub_zero] at ht
  rw [← le_sub_iff_add_le]
  exact (smul_le_smul_of_nonneg_right ht (zero_le_one (α:=Mat (Fock Z)))).trans
    (Matrix.le_iff.mpr (lowest_psd hM))

theorem patch_growth (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hg : D.uniform γ) (h : Small γ b C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g 0 i) (he : 0 ≤ τ) :
    Growth ((-τ) • D.taxed V t f + (τ*(γ/2)) • D.faultsAt s)
      (τ*(s.card * excess K ν γ C t - D.floorAt α g t f)) := by
  have ht := smul_le_smul_of_nonneg_left (D.patch_floor hr hd hb hv hz hg h hK hν hf hx) he
  have ha := (Matrix.nonneg_iff_posSemidef.mp (D.faultsAt_ge s)).isHermitian
  rw [Growth,symm_add,symm_real,symm_self (ha.smul (by simp [IsSelfAdjoint]))]
  rw [smul_add,smul_smul,smul_smul] at ht
  apply sub_nonneg.mp
  refine le_trans (sub_nonneg.mpr ht) (le_of_eq ?_)
  module

end Layout

end Embed

end Exciton
