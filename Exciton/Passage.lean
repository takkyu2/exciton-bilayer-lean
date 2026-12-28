module

public import Exciton.DewBound
public import Exciton.BeatTensor

/-! Ordered boundary insertions can be conjugated together with every interval of local evolution. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Passage

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I]
    {H S : Mat I} {Y : A → Mat I} {w p : A → ℝ} {l : List A} {r : ℝ}

/-- The original order is retained, including zero-length waiting intervals. -/
def chain (l : List A) (w : A → ℝ) (Y : A → Mat I) (H : Mat I) :=
  (l.map fun a => Y a * exp (w a • H)).prod

@[simp] theorem nil (w : A → ℝ) (Y : A → Mat I) (H : Mat I) :
    chain [] w Y H = 1 := rfl

theorem cons (a : A) (l : List A) (w : A → ℝ) (Y : A → Mat I) (H : Mat I) :
    chain (a::l) w Y H = Y a * exp (w a • H) * chain l w Y H := by
  rw [chain,List.map_cons,List.prod_cons,chain]

theorem transport (l : List A) (w : A → ℝ) (Y : A → Mat I) (H S : Mat I) :
    actBy S (chain l w Y H) = chain l w (fun a => actBy S (Y a)) (actBy S H) := by
  induction l with
  | nil => rw [nil,nil,act_trivial (Commute.one_right _)]
  | cons a l ih =>
    rw [cons,cons,actBy_prod,actBy_prod,act_exp,act_real,ih]

theorem estimate [Nonempty I] (h : Growth H r) (ht : ∀ a ∈ l, 0 ≤ w a)
    (hy : ∀ a ∈ l, ‖Y a‖ ≤ p a) :
    ‖chain l w Y H‖ ≤ (l.map p).prod * Real.exp ((l.map w).sum * r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hy a (List.mem_cons_self ..)
    have he := (h.scale (ht a (List.mem_cons_self ..))).exp_le
    have hp := ih (fun i hi => ht i (List.mem_cons_of_mem _ hi))
      (fun i hi => hy i (List.mem_cons_of_mem _ hi))
    rw [cons,List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,add_mul,Real.exp_add]
    refine (norm_mul_le ..).trans ((mul_le_mul ((norm_mul_le ..).trans (mul_le_mul ha he
      (norm_nonneg _) ((norm_nonneg _).trans ha))) hp (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans ha) (Real.exp_pos _).le)).trans_eq ?_)
    ring

theorem analytic {H S : ℂ → Mat I} (h : Differentiable ℂ H)
    (hs : Differentiable ℂ S) (l : List A) (w : A → ℝ) (Y : A → Mat I) :
    Differentiable ℂ fun z => chain l w (fun a => actBy (S z) (Y a)) (H z) := by
  induction l with
  | nil => exact differentiable_const _
  | cons a l ih =>
    simp only [cons]
    exact (((((diff_exp.comp hs).mul_const (Y a)).mul (diff_exp.comp hs.neg))).mul
      (diff_exp.comp (h.const_smul (w a)))).mul ih

theorem based {T Z : Type} [DecidableEq T] [Fintype Z] [DecidableEq Z]
    {j : Z → T} {s : Finset T} {H : Mat (Fock Z)} {Y : A → Mat (Fock Z)}
    (h : Based j s H) (hy : ∀ a ∈ l, Based j s (Y a)) (w : A → ℝ) :
    Based j s (chain l w Y H) := by
  induction l with
  | nil => exact .one
  | cons a l ih =>
    rw [cons]
    exact ((hy a (List.mem_cons_self ..)).times (h.real _).heat).times
      (ih fun i hi => hy i (List.mem_cons_of_mem _ hi))

end Passage

end Exciton
