module

public import Exciton.BareEnergy
public import Exciton.ChargeCut

/-! Every count in the product band admits a microscopic trial state of zero centered energy. -/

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

omit [Fintype Z] [DecidableEq Z] in
theorem attainable (hl : D.first ≤ m) (hr : m ≤ D.last) :
    ∃ u : D.Config, D.filling u = m := by
  induction m, hl using Nat.le_induction with
  | base =>
    exact ⟨fun a => ⟨(D.piece a).leftᶜ.card,mem_Icc.mpr ⟨le_rfl,(D.piece a).major⟩⟩,rfl⟩
  | succ m hm ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    have hh : ∃ a, (u a).val < (D.piece a).left.card := by
      by_contra! he
      have hs : D.last ≤ D.filling u := sum_le_sum fun a _ => he a
      omega
    obtain ⟨a,ha⟩ := hh
    let i : D.Spin a := ⟨(u a).val + 1, mem_Icc.mpr
      ⟨(mem_Icc.mp (u a).property).1.trans (Nat.le_succ _),ha⟩⟩
    have ht := D.put_number u a i
    rw [hu] at ht
    dsimp [i] at ht
    exact ⟨D.put u a i,by unfold i; omega⟩

theorem trial_zero (h : Routed D.label G g α) (θ : R → ℝ) (u : D.Config) (β t : ℝ) :
    D.spinUnit u u * D.thermal (bundle α g θ) β t * D.spinUnit u u = 0 := by
  rw [thermal,bare,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc,D.total_low,Matrix.mul_zero,zero_add,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  suffices (∑ i, D.spinUnit u u * bundle α g θ i * D.spinUnit u u) = 0 by rw [this,smul_zero,smul_zero]
  refine sum_eq_zero fun i _ => ?_
  let a := G.l i
  have hi : a ∈ G.ends i := by simp [a,Links.ends]
  have hh := D.proj_spin a u u
  have hh' : D.spinUnit u u * D.P a = D.spinUnit u u := by
    simpa only [conjTranspose_mul,(D.base a).well.cut.adj.eq,spinUnit,D.units_star]
      using congrArg Matrix.conjTranspose hh
  calc
    _ = D.spinUnit u u * (D.P a * bundle α g θ i * D.P a) * D.spinUnit u u := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hh',Matrix.mul_assoc _ (D.P a),hh]
    _ = _ := by rw [D.hop_free h hi,Matrix.mul_zero,Matrix.zero_mul]

omit [DecidableEq T] in
theorem thermal_keep (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ) (m : ℕ) :
    Commute (D.thermal (bundle α g θ) β t) (sectionAt Z m m) := by
  rw [section_equal]
  exact ((D.keep_total m).add_left
    ((Commute.sum_left _ _ _ fun i _ => keep_bundle m α g θ i).smul_left _)).smul_left _

end Layout

end Embed

end Exciton
