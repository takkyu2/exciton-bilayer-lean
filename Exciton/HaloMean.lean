module

public import Exciton.HaloLocal

/-! The radial increments are single circle averages of pointwise logarithmic differences. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}
variable {i j : I} {T B : Finset I} {k : ℕ} {r : ℝ}

variable {l : I → I → ℕ}

def restored (F : (I → ℝ) → ℝ) (i : I) (B : Finset I) (x : I → ℝ) (c : ℝ) :=
  F (pool (insert i B) x c) - F (pool B x c)

def annulus (F : (I → ℝ) → ℝ) (l : I → I → ℕ) (i : I) (S : Finset I) :
    ℕ → (I → ℝ) → ℝ → ℝ
  | 0 => restored F i (nearBy l i S 0)
  | k+1 => fun x c => restored F i (nearBy l i S (k+1)) x c -
        restored F i (nearBy l i S k) x c

omit [Fintype I] in
theorem Regular.restored_cont (hf : Regular F) (i : I) (B : Finset I) (x : I → ℝ) :
    Continuous (restored F i B x) :=
  (hf _ _).sub (hf _ _)

omit [Fintype I] in
theorem Regular.ring_cont (hf : Regular F) (i : I) (S : Finset I) (k : ℕ) (x : I → ℝ) :
    Continuous (annulus F l i S k x) := by
  cases k
  · exact hf.restored_cont ..
  exact (hf.restored_cont ..).sub (hf.restored_cont ..)

omit [Fintype I] in
theorem Regular.mean (hf : Regular F) (i : I) (S : Finset I) (k : ℕ) (x : I → ℝ) :
    layerAt F l i S k x = circleAvg (annulus F l i S k x) := by
  have he (k) : circleAvg (restored F i (nearBy l i S k) x) = raiseAt F l i S k x :=
    avg_sub (hf _ _) (hf _ _)
  cases k with
  | zero => exact (he 0).symm
  | succ k =>
    rw [layerAt,annulus,avg_sub (hf.restored_cont ..) (hf.restored_cont ..),he,he]

omit [Fintype I] in
theorem Regular.layer_flat (hf : Regular F) (i : I) (S : Finset I) (k : ℕ)
    (hb : ∀ c, FlatBound (fun x => annulus F l i S k x c) K) :
    FlatBound (layerAt F l i S k) K := by
  intro x j o u v hu hv
  simp only [diff,hf.mean]
  have hh t : Continuous (fun c => annulus F l i S k (t+Pi.single j u) c - annulus F l i S k t c) :=
    (hf.ring_cont (l:=l) i S k (t+Pi.single j u)).sub (hf.ring_cont (l:=l) i S k t)
  rw [← avg_sub (hf.ring_cont ..) (hf.ring_cont ..),
    ← avg_sub (hf.ring_cont ..) (hf.ring_cont ..),← avg_sub (hh _) (hh _)]
  exact avg_bound fun c => hb c x j o u v hu hv

end Knots

end Exciton
