module

public import Exciton.Flow
public import Exciton.Reversal

/-! Vanishing of the current at the origin and on every cut where the two twists are exact gradients. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}
variable {v : Mode X → ℂ}

theorem velocity_meter (hv : Parallel d v) (b : Bool) {a : ℝ}
    (h : v (x,b) - v (y,b) = a * Complex.I) (t : ℝ) (w : ℂ) :
    bracket (generatorQ d v) (pairLine d x y b t a w) = velocity d x y b t a w := by
  have h' : v (y,b) - v (x,b) = ↑(-a) * Complex.I := by
    rw [Complex.ofReal_neg,neg_mul,← h,neg_sub]
  simp only [velocity,pairLine,map_add,map_smul,step_meter hv,h,h',smul_smul,speed,mul_assoc]

def ExactCut (d : Pairing X) (g : Net X E) (Ω : Finset E) (A B : E → ℝ) (l : E → ℂ) :=
  ∃ v, Parallel d v ∧ ∀ i ∈ Ω, l i ≠ 0 →
    v (g.dst i,false) - v (g.src i,false) = A i * Complex.I ∧
    v (g.dst i,true) - v (g.src i,true) = ↑(-B i) * Complex.I

def signal (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ)
    (A B : E → ℝ) (β : ℝ) (z : Source) (l : E → ℂ) (w : ℂ) :=
  (exp (β • kernel d g Ω U A B w β z l) * flow d g Ω A B w l).trace

theorem ExactCut.zero (he : ExactCut d g Ω A B l) (U : ℝ) (hb : 0 < β)
    (z : Source) (w : ℂ) : signal d g Ω U A B β z l w = 0 := by
  obtain ⟨v,hv,h⟩ := he
  let W := kernel d g Ω U A B w β z l
  have hf : bracket (generatorQ d v) W = flow d g Ω A B w l := by
    rw [show W = shifted d (model d g Ω U A B w l) β z from rfl,model_meter hv]
    refine sum_congr rfl fun i hi => ?_
    by_cases hl : l i = 0
    · simp [hl]
    rw [edge,map_add,velocity_meter hv false (h i hi hl).1,
      velocity_meter hv true (h i hi hl).2]
    rfl
  have ht := trace_bracket (generatorQ d v) (β • W)
  rw [bracket_real,hf,Matrix.mul_smul,trace_smul,smul_eq_zero] at ht
  exact ht.resolve_left hb.ne'

theorem velocity_turn (d : Pairing X) (x y : X) (b : Bool) (t a : ℝ) :
    (velocity d x y b t a 0)ᵀ = -velocity d x y b t a 0 := by
  simp [velocity,speed,phase,step_turn]

theorem flow_turn (d : Pairing X) (g : Net X E) (Ω : Finset E) (A B : E → ℝ) (l : E → ℂ) :
    (flow d g Ω A B 0 l)ᵀ = -flow d g Ω A B 0 l := by
  simp only [flow,flux,transpose_sum,transpose_smul,transpose_add,velocity_turn,
    ← neg_add,smul_neg,sum_neg_distrib]

theorem signal_origin (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ)
    (A B : E → ℝ) (β : ℝ) (z : Source) (l : E → ℂ) :
    signal d g Ω U A B β z l 0 = 0 := by
  have he : signal d g Ω U A B β z l 0 = -signal d g Ω U A B β z l 0 := by
    unfold signal
    nth_rw 1 [← Matrix.trace_transpose]
    rw [transpose_mul,flow_turn,← Matrix.exp_transpose,
      transpose_smul,kernel_turn,Matrix.neg_mul,trace_neg,trace_mul_comm]
  exact neg_eq_self.mp he.symm

def Sections (d : Pairing X) (g : Net X E) (Ω : Finset E) (A B : E → ℝ) (n : ℕ) :=
  ∃ a : E → ℕ, ∀ k < n, ∀ l, (∀ i, a i = k → l i = 0) → ExactCut d g Ω A B l

theorem Sections.signal_le {n : ℕ} (he : Sections d g Ω A B n) (hs : Small g Ω U)
    (ha : Within Ω A B w 1) (hb : 2000 ≤ β) (hz : Strip β z) :
    ‖signal d g Ω U A B β z 1 w‖ ≤
      ‖partition (kernel d g Ω U A B w β z 1) β‖ * (Ω.card / 4^n) := by
  obtain ⟨a,he⟩ := he
  let H := hs.family ha hb hz d
  refine H.cut (a := a) (F := fun l => signal d g Ω U A B β z l w)
    (H.analytic.observable (flow_entire d g Ω A B w) β) ?_
    (fun k hk l _ hl => (he k hk l hl).zero U (by linarith) z w)
  intro l hl
  exact (cost_flow _ d hs ha hl).insert (H.bounds l hl).2 (by linarith)

end Exciton.Cold
