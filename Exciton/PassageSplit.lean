module

public import Exciton.Passage

/-! Trace separation for the complete noncommutative histories of two disjoint regions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Passage

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Clockwork Coupled Filter Topology
variable {T Z E A : Type} [Fintype Z] [DecidableEq Z] [DecidableEq T]
    {j : Z → T} {s r : Finset T} {H K M N : Mat (Fock Z)}
    {Y W : A → Mat (Fock Z)} {l : List A}

theorem splice (hd : Disjoint s r) (hh : Based j s H) (hk : Based j r K)
    (hy : ∀ a ∈ l, Based j s (Y a)) (hw : ∀ a ∈ l, Based j r (W a)) (w : A → ℝ) :
    chain l w (fun a => Y a * W a) (H+K) = chain l w Y H * chain l w W K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := hy a (List.mem_cons_self ..)
    have hu := hw a (List.mem_cons_self ..)
    have hf (i) (hi : i ∈ l) := hy i (List.mem_cons_of_mem a hi)
    have hg (i) (hi : i ∈ l) := hw i (List.mem_cons_of_mem a hi)
    have he := ((hh.real (w a)).commute (hk.real (w a)) hd)
    have hc := (hu.times (hk.real (w a)).heat).commute (based hh hf w) hd.symm
    rw [cons,cons,cons,ih hf hg,smul_add,Matrix.exp_add_of_commute _ _ he]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W a), (hu.commute (hh.real (w a)).heat hd.symm).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W a),← Matrix.mul_assoc (W a * _),hc.eq]
    simp only [Matrix.mul_assoc]

theorem separate (hd : Disjoint s r) (hh : Based j s H) (hk : Based j r K)
    (hm : Based j s M) (hn : Based j r N)
    (hy : ∀ a ∈ l, Based j s (Y a)) (hw : ∀ a ∈ l, Based j r (W a)) (w : A → ℝ) :
    meanTrace (M * N * chain l w (fun a => Y a * W a) (H+K)) =
      meanTrace (M * chain l w Y H) * meanTrace (N * chain l w W K) := by
  rw [splice hd hh hk hy hw,← Matrix.mul_assoc,Matrix.mul_assoc M N,
    (hn.commute (based hh hy w) hd.symm).eq,← Matrix.mul_assoc M,
    Matrix.mul_assoc (M * chain l w Y H)]
  exact (hm.times (based hh hy w)).separated (hn.times (based hk hw w)) hd

variable [Fintype E] [DecidableEq E] {L : List E} {n : ℕ}
    {U V : E → Mat (Fock Z)}

def recorded (S : Finset (Beats E n)) (U : E → Mat (Fock Z)) :=
  pick S (fun p => U p.2)

def side (L : List E) (S : Finset (Beats E n)) (U : E → Mat (Fock Z)) (H N : Mat (Fock Z)) :=
  meanTrace (N * chain (rounds L n) (fun _ => stride E n) (recorded S U) H)

omit [Fintype E] [DecidableEq T] in
theorem recorded_based (hu : ∀ i, Based j s (U i)) (S : Finset (Beats E n)) (p : Beats E n) :
    Based j s (recorded S U p) := by
  unfold recorded pick
  split
  · exact hu _
  exact .one

theorem boundary_product (hd : Disjoint s r) (hh : Based j s H) (hk : Based j r K)
    (hm : Based j s M) (hn : Based j r N)
    (hu : ∀ i, Based j s (U i)) (hv : ∀ i, Based j r (V i)) (c : E → ℂ)
    (hL : Whole L) (n : ℕ) :
    meanTrace (M * N * rotation (H+K) (fun e => c e • (U e * V e)) L (dt n) ^ n) =
      ∑ S : Finset (Beats E n), bill c S * (side L S U H M * side L S V K N) := by
  have ho := rounds_full hL n
  rw [Clockwork.rotation,← rounds_mul]
  simp only [beat,smul_smul,← Complex.coe_smul (dt n) (c _ • _)]
  have ht := unroll (fun p : Beats E n => factorAt c n p • (U p.2 * V p.2))
    (fun _ => exp (stride E n • (H+K))) ho.once
  rw [ho.full,powerset_univ] at ht
  erw [ht]
  rw [Matrix.mul_sum,meanTrace,trace_sum,sum_div]
  refine sum_congr rfl ?_
  intro S _
  rw [separate_scale S (fun p => U p.2 * V p.2) _ (factorAt c n) ho,
    Matrix.mul_smul,trace_smul,smul_eq_mul,mul_div_assoc]
  have he : pick S (fun p => U p.2 * V p.2) =
      fun p => recorded S U p * recorded S V p := by
    funext p
    by_cases h : p ∈ S <;> simp [pick,recorded,h]
  rw [he]
  exact congrArg (bill c S * ·) (separate (l:=rounds L n) hd hh hk hm hn
    (fun p _ => recorded_based hu S p) (fun p _ => recorded_based hv S p)
    (fun _ => stride E n))

theorem boundary_limit [Nonempty E] (hd : Disjoint s r) (hh : Based j s H) (hk : Based j r K)
    (hm : Based j s M) (hn : Based j r N)
    (hu : ∀ i, Based j s (U i)) (hv : ∀ i, Based j r (V i)) (c : E → ℂ)
    (hL : Whole L) :
    Tendsto (fun n => ∑ S : Finset (Beats E n), bill c S * (side L S U H M * side L S V K N))
      atTop (𝓝 (meanTrace (M * N * exp (H + K + ∑ i, c i • (U i * V i))))) := by
  simp only [← boundary_product hd hh hk hm hn hu hv c hL]
  have he := (rotate_limit (H+K) (fun i => c i • (U i * V i)) hL).const_mul (M*N)
  exact ((traceLinearMap (Fock Z) ℂ ℂ).toContinuousLinearMap.continuous.continuousAt.tendsto.comp
    he).div_const _

end Passage

end Exciton
