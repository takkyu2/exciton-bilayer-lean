module

public import Exciton.BeatTensor

/-! Clock expansion of the angular trace at a thermal cut with an arbitrary product observable. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Clockwork

open Coupled Desk Filter Topology
variable {E A I : Type} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {k n m : ℕ} {s t : ℝ} {l : List E} {L : List A}

variable (D : ∀ i, Mat (X i)) (W : E → ∀ i, Mat (X i)) (c : E → ℂ)
variable (f : (i : I) → X i → ℝ) (R : ∀ i, ℂ → Mat (X i))
  (q : ℝ) (t₀ : ℂ) (θ : I → ℂ) (O : (i : I) → Mat (X i))

def readings (l : List E) (S : Finset (Beats E n)) (i : I) :=
  (cutTag f R t₀ θ i * O i * programAt D W l S i).trace

def summed (l : List E) (n : ℕ) :=
  ∑ S : Finset (Beats E n), bill c S * ∏ i, readings D W f R t₀ θ O l S i

theorem read_sum (l : List E) (n : ℕ) :
    matrixSample f R q t₀ θ (tensor O * evaluated D W c l n) =
      Complex.exp (-(q*t₀*Complex.I)) * summed D W c f R t₀ θ O l n := by
  rw [matrixSample,← Matrix.mul_assoc,evaluated,Matrix.mul_sum,trace_sum,summed]
  refine congrArg (Complex.exp (-(q*t₀*Complex.I)) * ·) (sum_congr rfl ?_)
  intro S _
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,tensor_mul,tensor_mul,tensor_trace]
  rfl

theorem operator_limit [Nonempty E] [∀ i, Nonempty (X i)] (hl : Whole l) :
    Tendsto (evaluated D W c l) atTop
      (𝓝 (exp (sumLocal D + ∑ i, c i • tensor (W i)))) := by
  have ht := rotate_limit (sumLocal D) (fun i => c i • tensor (W i)) hl
  exact ht.congr (fun n => product_expansion D W c hl n)

theorem sample_limit [Nonempty E] [∀ i, Nonempty (X i)] (hl : Whole l) :
    Tendsto (fun n => Complex.exp (-(q*t₀*Complex.I)) * summed D W c f R t₀ θ O l n)
      atTop (𝓝 (matrixSample f R q t₀ θ
        (tensor O * exp (sumLocal D + ∑ i, c i • tensor (W i))))) := by
  simp only [← read_sum]
  have hc : Continuous (fun M : Mat (Word X) => matrixSample f R q t₀ θ (tensor O * M)) := by
    unfold matrixSample
    fun_prop
  exact (hc.tendsto _).comp (operator_limit D W c hl)

end Clockwork

end Exciton
