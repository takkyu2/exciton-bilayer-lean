module

public import Exciton.FrozenMass

/-! An exact Peierls comparison for prescribed low spins, now with every incident hop restored. -/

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

variable {Q : Mat (Fock Z)}

variable {J : Finset ι}

omit [DecidableEq T] in
theorem mute_keep (J : Finset ι) (g : Net Z R) (α : R → ι) (m : ℕ) (β t : ℝ) :
    Commute (D.thermal (mute J (bundle α g 0)) β t) (sectionAt Z m m) := by
  rw [mute_eq]
  exact D.thermal_keep _ _ _ _ _ _

theorem restore_cut (hr : Routed D.label G g α) (hp : Cut Q)
    (hc : Commute (D.thermal (mute (incident G s) (bundle α g 0)) β t) Q)
    (hz : ∀ a ∈ s, D.P a * Q = Q) :
    massOf Q (D.thermal (mute (incident G s) (bundle α g 0)) β t) ≤
      massOf Q (D.thermal (bundle α g 0) β t) := by
  let V := bundle α g 0
  let J := incident G s
  have hx := D.thermal_adj (mute_adj (bundle_adj α g 0) J) β t
  have hy := D.thermal_adj (bundle_adj α g 0) β t
  have he : Q * (∑ i ∈ J, V i) * Q = 0 := by
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨a,ha,hb⟩ := in_incident.mp hi
    have ht := congrArg Matrix.conjTranspose (hz a ha)
    rw [conjTranspose_mul,hp.adj.eq,(D.base a).well.cut.adj.eq] at ht
    calc
      _ = (Q * D.P a) * V i * (D.P a * Q) := by rw [ht,hz a ha]
      _ = 0 := by
          have hi' : D.P a * V i * D.P a = 0 := D.hop_free hr hb 0
          rw [Matrix.mul_assoc Q,← Matrix.mul_assoc _ (D.P a) Q,
            Matrix.mul_assoc Q (D.P a * V i),hi',Matrix.mul_zero,Matrix.zero_mul]
  have ht : D.thermal V β t - D.thermal (mute J V) β t = (-β*t) • ∑ i ∈ J, V i := by
    rw [thermal,thermal,bare,bare,← smul_sub,add_sub_add_left_eq_sub,
      ← smul_sub,mute_sum,show Jᶜ = univ \ J by ext; simp,← sum_sdiff (f:=V) (subset_univ J),add_sub_cancel_left,smul_smul]
  have hh := peierls hx hy hp hc 0
  change _ + mean _ Q (D.thermal V β t - D.thermal (mute J V) β t) ≤ _ at hh
  rw [ht] at hh
  simpa only [Thermal.mean,LinearMap.coe_mk,AddHom.coe_mk,massOf,Matrix.mul_smul,Matrix.smul_mul,
    he,smul_zero,Matrix.mul_zero,trace_zero,Complex.zero_re,add_zero,one_mul,Real.exp_zero] using hh

theorem Budget.local_pattern [Nonempty T] {D : Layout T Z U} (q : D.Budget G α g m p K d γ b β t)
    (hn : s.card ≤ n) (hs : 2*(p*K)*n ≤ Fintype.card T)
    (hc : affordable p K d γ b β t (n*(K+1))) (u : D.Config) :
    patternFloor p K d γ b (β*t^2) n * D.packet α g 0 m β t ≤
      massOf (partAt m (D.units s u u)) (D.thermal (bundle α g 0) β t) := by
  have ht := D.hold_config (s:=s) (M:=D.thermal (mute (incident G s) (bundle α g 0)) β t)
    (fun a ha i j => D.isolated_unit q.route ha i j β t) u
  refine (q.frozen_mass hn hs hc u).trans
    (D.restore_cut q.route (ht.part m) ((D.mute_keep _ _ _ _ _ _).mul_right ht.stable) ?_)
  intro a ha
  rw [partAt,(ht.number m).eq,← Matrix.mul_assoc,D.units_at ha,← Matrix.mul_assoc,D.unit_in]

end Layout

end Embed

end Exciton
