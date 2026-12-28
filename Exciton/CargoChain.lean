module

public import Exciton.CargoHeat

/-! Ordered spin insertions and bounded contact corrections share a single norm budget. -/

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

namespace Dressed

theorem null (j : Z → T) (d : ℕ) (H : ι → Mat (Fock Z)) :
    Dressed j d H 0 0 (0 : ι → Mat (Fock Z × Y)) :=
  ⟨le_rfl,fun L C _ _ => by rw [map_zero,norm_zero,mul_zero]⟩

theorem sum {E : Type} {U : E → Mat (Fock Z × Y)} {f : E → ℝ} (F : Finset E)
    (h : ∀ i ∈ F, Dressed j d H 0 (f i) (fun _ => U i)) :
    Dressed j d H 0 (∑ i ∈ F, f i) (fun _ => ∑ i ∈ F, U i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [sum_empty]; exact null j d H
  | @insert a F ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem sub (h : Dressed j d H t p A) (k : Dressed j d H t q B) :
    Dressed j d H t (p+q) (A-B) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_smul,← sub_eq_add_neg] using h.add (k.coeff (-1))

theorem ordered [Nonempty Y] [Fintype ι] {E : Type} {w : E → ℝ} {l : List E}
    {L : Mat (Fock Z × Y)} (h : Dressed j d H 0 p (fun _ => L))
    (hw : ∀ a ∈ l, 0 ≤ w a) (W : E → Mat Y) :
    Dressed j d H (l.map w).sum
      ((l.map fun a => ‖W a‖).prod * Real.exp ((l.map w).sum*p))
      (fun i => Passage.chain l w (fun a => outerCopy (Fock Z) (W a)) (innerCopy Y (H i)+L)) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.prod_nil,zero_mul,Real.exp_zero,mul_one,Passage.nil]
    exact initial
  | cons a l ih =>
    have hz := ((bare (W a)).times (h.heat (hw a (List.mem_cons_self ..)))).times
      (ih fun i hi => hw i (List.mem_cons_of_mem _ hi))
    rw [zero_add,mul_mul_mul_comm,← Real.exp_add,← add_mul] at hz
    simp only [List.map_cons,List.sum_cons,List.prod_cons,Passage.cons]
    exact hz

end Dressed

end Embed.Layout

end Exciton
