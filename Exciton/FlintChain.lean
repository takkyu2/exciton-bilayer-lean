module

public import Exciton.FlintCore

/-! Rotate each selected exchange in a noncommutative ordered product, keeping all waiting times. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

open Coupled Clockwork
variable [Fintype X] [DecidableEq X] {E : Type} [Fintype E] [DecidableEq E]
    {S : Finset E} {l : List E} {Y₀ : E → Mat X} {H H' : Mat X} {u : X → ℝ} {c : E → ℂ}

theorem rotate_steps (hl : Whole l) (hy : ∀ p, pick S c p • rotate u (Y₀ p) = Y₀ p)
    (H₀ : E → Mat X) :
    (∏ i ∈ S, c i) • rotate u (l.map fun i => Y₀ i * H₀ i).prod =
      (l.map fun i => Y₀ i * rotate u (H₀ i)).prod := by
  have he (l : List E) :
      (l.map (pick S c)).prod • rotate u (l.map fun i => Y₀ i * H₀ i).prod =
        (l.map fun i => Y₀ i * rotate u (H₀ i)).prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.prod_cons,times]
      rw [mul_smul,← Matrix.mul_smul,ih,← Matrix.smul_mul,← Matrix.smul_mul,hy]
  have hp : (l.map (pick S c)).prod = ∏ i ∈ S, c i := by
    rw [hl.prod]
    simp only [pick,← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [← hp,he]

theorem chain (hl : Whole l) (hH : rotate u H = H')
    (hy : ∀ p, pick S c p • rotate u (Y₀ p) = Y₀ p) (w : E → ℝ) :
    (∏ i ∈ S, c i) • rotate u (Passage.chain l w Y₀ H) = Passage.chain l w Y₀ H' := by
  unfold Passage.chain
  rw [rotate_steps hl hy (fun i => exp (w i • H))]
  simp only [heating,coefficient,hH]

theorem ordered_trace (hl : Whole l) (hH : rotate u H = H')
    (hy : ∀ p, pick S c p • rotate u (Y₀ p) = Y₀ p) (w : E → ℝ) (J : Mat X) :
    (rotate u J * Passage.chain l w Y₀ H').trace =
      (∏ i ∈ S, c i) * (J * Passage.chain l w Y₀ H).trace := by
  rw [← chain hl hH hy,Matrix.mul_smul,← times,Matrix.trace_smul,trace_eq,smul_eq_mul]

end Exciton.Flint
