module

public import Exciton.Moves
public import Exciton.Positivity

/-! Full interacting bilayer and exciton observable in the new basis. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {X : Type} [Fintype X] [DecidableEq X]

variable {E : Type} [Fintype E] {g : Net X E}
    {d : Pairing X} {V : Matrix (Fock X) (Space X) ℂ}

def insertion (d : Pairing X) (x y : X) := step d x y false * step d x y true

def interaction (d : Pairing X) (x : X) :=
  step d x x false * (1 - step d x x true)

def line (d : Pairing X) (x y : X) (b : Bool) (t a : ℝ) :=
  weight t a • step d x y b + weight t (-a) • step d y x b

def link (d : Pairing X) (g : Net X E) (A B : E → ℝ) (e : E) :=
  line d (g.dst e) (g.src e) false (g.amp e) (A e) +
  line d (g.dst e) (g.src e) true (g.amp e) (-B e)

def molecular (d : Pairing X) (g : Net X E) (U : ℝ) (A B : E → ℝ) :=
  (∑ e, link d g A B e) - U • (∑ x, interaction d x)

theorem Rotation.exciton_pair (h : Rotation d V) (x y : X) :
    Through V (exciton x * (exciton y)ᴴ) (insertion d x y) := by
  simpa only [original_fst,original_snd,← mul_kronecker_mul,mul_one,one_mul,
    exciton_product,insertion] using (h.step x y false).mul (h.step x y true)

theorem Rotation.interact (h : Rotation d V) (x : X) :
    Through V (hop x x false * hop x x true) (interaction d x) := by
  have ht : hop x x true = 1 - original x x true := by
    rw [hop_diag_true,original_snd,kron_sub_right,one_kronecker_one]
  rw [hop_false,← original_fst,ht]
  exact (h.step x x false).mul (Through.one.sub (h.step x x true))

theorem Rotation.layer_one (h : Rotation d V) (g : Net X E) (A : E → ℝ) :
    Through V (forward g A false + (forward g A false)ᴴ)
      (∑ e, line d (g.dst e) (g.src e) false (g.amp e) (A e)) := by
  rw [forward,conjTranspose_sum,← sum_add_distrib]
  apply Through.sum
  intro e _
  rw [conjTranspose_smul,Complex.star_def,weight_conj,hop_false,conjTranspose_kronecker,
    conjTranspose_one,singleHop_adj,← original_fst,← original_fst]
  exact ((h.step _ _ _).smul _).add ((h.step _ _ _).smul _)

theorem Rotation.layer_two (h : Rotation d V) (hg : Proper g) (B : E → ℝ) :
    Through V (-(forward g B true + (forward g B true)ᴴ))
      (∑ e, line d (g.dst e) (g.src e) true (g.amp e) (-B e)) := by
  rw [forward,conjTranspose_sum,← sum_add_distrib,← sum_neg_distrib]
  apply Through.sum
  intro e _
  rw [conjTranspose_smul,Complex.star_def,weight_conj,hop_true,ite_eq_right (hg e),
    zero_sub,kronecker_neg,conjTranspose_neg,conjTranspose_kronecker,conjTranspose_one,
    singleHop_adj,smul_neg,smul_neg,neg_add,neg_neg,neg_neg,add_comm,line,neg_neg,
    ← original_snd,← original_snd]
  exact ((h.step _ _ _).smul _).add ((h.step _ _ _).smul _)

theorem Rotation.total (h : Rotation d V) (hg : Proper g) (U : ℝ) (A B : E → ℝ) :
    Through V (-(full g U A B)) (molecular d g U A B) := by
  rw [full,neg_add,neg_add,neg_neg,← sub_eq_add_neg]
  unfold molecular link
  rw [sum_add_distrib]
  exact ((h.layer_one g A).add (h.layer_two hg B)).sub
    ((Through.sum univ (fun x _ => h.interact x)).real _)

theorem molecular_moves (d : Pairing X) (g : Net X E) (U : ℝ) (A B : E → ℝ) :
    Moves d (molecular d g U A B) 0 := by
  have hl (x y : X) (b : Bool) (t a : ℝ) : Moves d (line d x y b t a) 0 :=
    ((step_moves d x y b).smul _).add ((step_moves d y x b).smul _)
  apply Moves.sub
  · exact Moves.sum _ fun _ _ => (hl _ _ _ _ _).add (hl _ _ _ _ _)
  exact (Moves.sum _ fun x _ =>
    (step_moves d x x false).mul0 (Moves.one.sub (step_moves d x x true))).real _

open NormedSpace

def traceAt (d : Pairing X) (q : Q) (M : Mat (Space X)) :=
  (select d q * M).trace

theorem traceAt_eq (d : Pairing X) (q : Q) (M : Mat (Space X)) :
    traceAt d q M = ∑ s with qsum d s = q, M s s := by
  simp [traceAt,trace,select,diagonal_mul,sum_filter,ite_mul]

theorem Rotation.canonical (h : Rotation d V) (hg : Proper g) (U β : ℝ) (A B : E → ℝ) :
    Through (rows (headCount d) V) ((-β) • H g (headCount d) U A B)
      (β • molecular d g U A B) := by
  have he := h.compress (h.total hg U A B) (headCount d)
  rw [show block (headCount d) (-full g U A B) = -H g (headCount d) U A B from rfl] at he
  have ht := (molecular_moves d g U A B).comm 0
  let W := rows (headCount d) V
  have hw : W * select d 0 = W := by
    rw [← h.rows_left,← Matrix.mul_assoc]
    have hv : W * Wᴴ = 1 := by
      have hh := h.compress Through.one (headCount d)
      rw [Matrix.mul_one] at hh
      unfold W
      rw [← hh]
      ext i j
      simp [block,Matrix.one_apply,(embed_inj _).eq_iff]
    change W * Wᴴ * W = W
    rw [hv,Matrix.one_mul]
  rw [neg_smul,← smul_neg,he]
  apply Through.real
  rw [Through,Matrix.mul_assoc,h.rows_left,Matrix.mul_assoc,ht.eq,← Matrix.mul_assoc,hw]

theorem partition_eq (hg : Proper g) (d : Pairing X) (U β : ℝ) (A B : E → ℝ) :
    (Z g (headCount d) U β A B : ℂ) =
      traceAt d 0 (exp (β • molecular d g U A B)) := by
  obtain ⟨V,h⟩ := rotation d
  have he := h.compress Through.one (headCount d)
  have ht := through_trace (h.canonical hg U β A B) he
  have hh : block (headCount d) (1 : Mat (Fock X)) = 1 := by
    ext i j
    simp [block,Matrix.one_apply,(embed_inj _).eq_iff]
  rw [hh,mul_one,h.rows_left,mul_one] at ht
  rw [← heat_trace]
  exact ht

theorem correlation_eq (hg : Proper g) (d : Pairing X) (U β : ℝ) (A : E → ℝ) (x y : X) :
    G g (headCount d) U β A x y =
      traceAt d 0 (exp (β • molecular d g U A A) * insertion d x y) /
      traceAt d 0 (exp (β • molecular d g U A A)) := by
  obtain ⟨V,h⟩ := rotation d
  have ht := through_trace (h.canonical hg U β A A) (h.compress (h.exciton_pair x y) _)
  rw [h.rows_left,Matrix.mul_assoc] at ht
  rw [G,partition_eq hg]
  exact congrArg (· / _) ht

end Orbital
end Exciton
