module

public import Exciton.Cooling

/-! A compact neighborhood controlled under odd powers by rank-one compression. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Filter Topology Metric
variable {I : Type} [Fintype I] [DecidableEq I] {P A B V : Mat I} {d u t β : ℝ}
structure Pin (P : Mat I) : Prop where
  mass : P.trace = 1
  sq : P * P = P
  collapse : ∀ B : Mat I, P * B * P = (P * B * P).trace • P

def normal (A : Mat I) := A.trace⁻¹ • A

def near (P : Mat I) (d : ℝ) (A : Mat I) :=
  A.trace ≠ 0 ∧ normal A ∈ closedBall P d

theorem near_scale (h : near P d A) {c : ℂ} (hc : c ≠ 0) : near P d (c • A) := by
  have he : normal (c • A) = normal A := by
    rw [normal,normal,trace_smul,smul_eq_mul,smul_smul,_root_.mul_inv_rev, mul_assoc,inv_mul_cancel₀ hc,mul_one]
  exact ⟨by rw [trace_smul,smul_eq_mul]; exact mul_ne_zero hc h.1,he.symm ▸ h.2⟩

theorem near_mem (h : A.trace ≠ 0) (hc : normal A = P) (hd : 0 < d) :
    ∀ᶠ B in 𝓝 A, near P d B := by
  have ht : ContinuousAt (fun M : Mat I => M.trace) A :=
    (continuous_id.matrix_trace).continuousAt
  have hn : ContinuousAt normal A := (ht.inv₀ h).smul continuousAt_id
  exact (ht.eventually_ne h).and (hn (by rw [hc]; exact closedBall_mem_nhds _ hd))

theorem Pin.tube (h : Pin P) :
    ∃ d > 0, ∀ᶠ A in 𝓝 P, near P d A ∧ ∀ B ∈ closedBall P d, near P d (A * B * A) := by
  have hs : (P * P * P).trace ≠ 0 := by rw [h.sq,h.sq,h.mass]; exact one_ne_zero
  have ht : Continuous (fun A : Mat I => (P * A * P).trace) :=
    ((continuous_const.mul continuous_id).mul continuous_const).matrix_trace
  obtain ⟨d,hd,hh⟩ := nhds_basis_closedBall.eventually_iff.mp (ht.continuousAt.eventually_ne hs)
  have hn : P.trace ≠ 0 := h.mass.symm ▸ one_ne_zero
  refine ⟨d,hd,(near_mem hn (by rw [normal,h.mass,inv_one,one_smul]) hd).and ?_⟩
  apply (isCompact_closedBall P d).eventually_forall_of_forall_eventually
  intro B hb
  have hb' : (P * B * P).trace ≠ 0 := hh hb
  have he : normal (P * B * P) = P := by
    unfold normal
    conv => lhs; rhs; rw [h.collapse]
    rw [inv_smul_smul₀ hb']
  exact (((continuous_fst.mul continuous_snd).mul continuous_fst).tendsto (P,B)).eventually
    (near_mem hb' he hd)

theorem odd (ha : near P d A) (hh : ∀ B ∈ closedBall P d, near P d (A * B * A)) (n : ℕ) :
    near P d (A ^ (2*n+1)) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    let X := A ^ (2*n+1)
    have ht := near_scale (hh _ ih.2) ih.1
    have he : X.trace • (A * normal X * A) = A * X * A := by
      rw [normal,Matrix.mul_smul,Matrix.smul_mul,smul_inv_smul₀ ih.1]
    rw [show 2*n.succ+1 = (2*n+1+1)+1 by omega,pow_succ,pow_succ',← he]
    exact ht

end EdgeLimit

end Exciton
