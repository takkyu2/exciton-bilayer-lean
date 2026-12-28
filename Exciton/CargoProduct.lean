module

public import Exciton.Cargo

/-! Concatenation preserves the total clock time and multiplies the norm budgets. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Filter Topology Passage
open scoped Kronecker
variable {T ι Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    {j : Z → T} {d : ℕ} {H : ι → Mat (Fock Z)} {t p q u C : ℝ}
    {A B : ι → Mat (Fock Z × Y)}

omit [DecidableEq Y] in
theorem history_join (H : ι → Mat (Fock Z)) (l k : List (Parcel Z)) (V W : Mat Y) :
    history H l V * history H k W = history H (l++k) (V*W) := by
  funext i
  rw [Pi.mul_apply,history,history,history,← mul_kronecker_mul]
  simp only [Passage.chain,List.map_append,List.prod_append]

namespace Dressed

theorem times (h : Dressed j d H t p A) (k : Dressed j d H u q B) :
    Dressed j d H (t+u) (p*q) (A*B) := by
  refine ⟨mul_nonneg h.1 k.1,fun L C hc hl => ?_⟩
  rw [← mul_assoc,mul_right_comm]
  refine h.2 (L.comp (LinearMap.mulRight ℂ B)) (C*q) (mul_nonneg hc k.1) ?_
  intro l V hv ht
  rw [mul_right_comm]
  refine k.2 (L.comp (LinearMap.mulLeft ℂ (history H l V))) _
    (mul_nonneg hc (mul_nonneg hv.cost (norm_nonneg _))) ?_
  intro r W hw hu
  change ‖L (history H l V * history H r W)‖ ≤ _
  rw [history_join]
  have hs : admissible j d (l++r) := by
    intro a ha
    exact (List.mem_append.mp ha).elim (hv a) (hw a)
  have he : elapsed (l++r) = t+u := by
    simp only [elapsed,List.map_append,List.sum_append,← ht,← hu]
  refine (hl _ _ hs he).trans ?_
  rw [show invoice (l++r) = invoice l * invoice r by simp [invoice]]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_mul_le V W)
    (mul_nonneg hv.cost hw.cost)) hc).trans_eq ?_
  ring

theorem times_zero (h : Dressed j d H 0 p A) (k : Dressed j d H 0 q B) :
    Dressed j d H 0 (p*q) (A*B) := by
  simpa only [add_zero] using h.times k

theorem bare (W : Mat Y) : Dressed j d H 0 ‖W‖ (fun _ => outerCopy (Fock Z) W) := by
  have hh : admissible j d ([] : List (Parcel Z)) := by simp [admissible]
  have hh' := word (H:=H) hh W
  unfold history at hh'
  simpa only [elapsed,invoice,List.map_nil,List.sum_nil,List.prod_nil,
    one_mul,Passage.nil] using! hh'

theorem entry [Nonempty Y] {M : Mat (Fock Z)} (hm : Priced j d M p) :
    Dressed j d H 0 p (fun _ => innerCopy Y M) := by
  have hh : admissible j d [(0,M,p)] := by simpa [admissible] using hm
  have hh' := word (H:=H) hh (1:Mat Y)
  unfold history at hh'
  simpa only [elapsed,invoice,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.prod_cons,List.prod_nil,add_zero,mul_one,norm_one,Passage.cons,
    Passage.nil,zero_smul,exp_zero,Matrix.mul_one] using! hh'

theorem initial [Nonempty Y] : Dressed j d H 0 1 (1 : ι → Mat (Fock Z × Y)) := by
  have he : outerCopy (Fock Z) (1:Mat Y) = 1 := one_kronecker_one
  simpa only [he,norm_one] using! bare (H:=H) (j:=j) (d:=d) (1:Mat Y)

theorem power [Nonempty Y] (h : Dressed j d H t p A) (n : ℕ) :
    Dressed j d H (n*t) (p^n) (A^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul]; exact initial
  | succ n ih => rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.times h

end Dressed

end Embed.Layout

end Exciton
