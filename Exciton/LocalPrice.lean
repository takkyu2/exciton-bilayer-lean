module

public import Exciton.ThermalStretch

/-! A small uniform multiplicative cost for an arbitrary real change at one island. -/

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

variable {g' : Net Z R} {b' : ℝ} {V' : ι → Mat (Fock Z)}

theorem compare_contacts [Nonempty T] (hr : Routed D.label G g α) (hr' : Routed D.label G g' α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hw' : Bound α g' b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (ht : |t| ≤ weakRadius p K γ b d) (hc : winter p K γ ≤ β)
    (hm : D.margin m p) (hu : 0 < u) (h : Small γ ((1+2*u)*b) C t d)
    (h₁ : β*toll γ (strength γ b d) t ≤ 1) (h₂ : β*toll γ C t ≤ 1)
    (hx : ∀ i ∉ incident G {a}, bundle α g' 0 i = bundle α g 0 i)
    (hprice : u*x = 9*limitFactor p K) :
    Exciton.Z (D.assemble g' t) m U β 0 0 ≤ Real.exp x * Exciton.Z (D.assemble g t) m U β 0 0 := by
  let V := stretch u (bundle α g 0) (bundle α g' 0)
  have hv := stretch_op hu.le (bundle_norm hw 0) (bundle_norm hw' 0)
  have hz : ∀ c i, c ∈ G.ends i → D.P c * V i * D.P c = 0 := by
    intro c i hi
    simp only [V,stretch,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.add_mul,
      Matrix.sub_mul,Matrix.smul_mul,D.hop_free hr hi,D.hop_free hr' hi,sub_zero,smul_zero,add_zero]
  have hd' (i) (hi : i ∉ incident G {a}) : V i = bundle α g 0 i := by
    simp [V,stretch,hx i hi]
  have hs (i) : Commute (V i) (numberBlock Z m) :=
    (keep_bundle m α g' 0 i).add_left (((keep_bundle m α g' 0 i).sub_left
      (keep_bundle m α g 0 i)).smul_left _)
  have hp := D.patch_canonical hr hd hb hw hg hK hβ ht hc hm
    (by positivity) hv hz h hd' hs Exciton.Bound.one
  rw [Matrix.mul_one,card_singleton,pow_one] at hp
  have ha := D.thermal_adj (bundle_adj α g 0) β t
  have ha' := D.thermal_adj (bundle_adj α g' 0) β t
  have hm' : 0 ≤ D.packet α g 0 m β t := mass_ge (section_cut ..) ha
  have he : D.packet α g' 0 m β t ≤ Real.exp x * D.packet α g 0 m β t := by
    apply secant ha ha' (section_cut ..) (D.thermal_keep ..) hu
    rw [← D.stretch_eq,hprice]
    exact (Complex.re_le_norm _).trans (hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (local_limit p K d h₁ h₂) (by norm_num)) hm'))
  have ht0 : D.twist (0 : R → ℝ) = 0 := by
    ext i
    cases i <;> rfl
  rw [D.packet_eq hr.proper,D.packet_eq hr'.proper,ht0,neg_zero,mul_left_comm] at he
  exact le_of_mul_le_mul_left he (Real.exp_pos _)

end Layout


end Embed

end Exciton
