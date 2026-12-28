module

public import Exciton.BeatRead

/-! A spectator register evolves for the whole unit interval. -/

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


omit [Fintype A] [DecidableEq A] in
theorem timed (H : Mat I) (l : List A) (v : A → ℝ) :
    (l.map (fun i => exp (v i • H))).prod = evol H ((l.map v).sum:ℝ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,ih,List.sum_cons,Complex.ofReal_add,evol_add]
    simp [evol,Complex.coe_smul]

omit [Fintype I] [DecidableEq I] in
theorem still [Nonempty E] (hl : Whole l) (hn : 0 < n) {i : I} (hi : ∀ e, W e i = 1)
    (S : Finset (Beats E n)) :
    programAt D W l S i = exp (D i) := by
  have he (p : Beats E n) : stepAt D W S p i = exp (stride E n • D i) := by
    simp [stepAt,pick,hi]
  simp only [programAt,he]
  rw [timed (D i) (rounds l n) (fun _ => stride E n),round_duration hl hn,Complex.ofReal_one,evol_one]

end Clockwork

end Exciton
