module

public import Exciton.RimeMean
public import Exciton.RimeField

/-! Mixed log increments of signed translations, including the reference quadratic form. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {b b' : I → ℝ} {ρ : (I → T) → ℝ} {q : (I → T) → E}
    {U : (I → T) → E → ℝ} {G : (I → T) → E → E}

variable {V : I → T → E} {k : I → T → ℝ}


theorem dot_left (a b y : E) : dot (a+b) y = dot a y + dot b y := by
  rw [dot_swap,map_add,dot_swap y a,dot_swap y b]

variable [FiniteDimensional ℝ E]

theorem Jet.shift_cross (h : Jet f g H D) (L : E →ₗ[ℝ] E) (x z a w : E)
    (r s t : ℝ) :
    ∃ y, shiftU L f (z+a+w) (r+s+t) x - shiftU L f (z+w) (r+t) x -
      (shiftU L f (z+a) (r+s) x - shiftU L f z r x) = dot a (w+H y w) := by
  obtain ⟨y,hy⟩ := h.rectangle (L x+z) a w
  refine ⟨y,?_⟩
  simp only [shiftU,← add_assoc (L x),dot_left,norm_add_sq_real,inner_add_left,map_add]
  rw [show dot a w = inner ℝ a w by rfl]
  linarith only [hy]

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem log_freq (U : (I → T) → E → ℝ) (x : E) (σ : I → T) :
    Real.log (freq U x σ) = -U σ x - Real.log (pay U x) := by
  rw [freq,Real.log_div (Real.exp_pos _).ne' (pay_pos ..).ne',Real.log_exp]

def MixedBound (V : I → T → E) (H : E → E →ₗ[ℝ] E) (R : I → I → ℝ) :=
  ∀ i j, i ≠ j → ∀ a b c d y,
    |dot (V i a-V i b) ((V j c-V j d) + H y (V j c-V j d))| ≤ R j i / 2

theorem Jet.influence (h : Jet f g H D) (hr : ∀ i j, 0 ≤ R j i)
    (hv : MixedBound V H R) (L : E →ₗ[ℝ] E) (k : I → T → ℝ) (x : E) :
    Influence (freq (shiftedU L f (Bath.total V) (Bath.total k)) x) R := by
  refine ⟨⟨freq_pos _ _,freq_sum _ _⟩,hr,fun i j hij σ c a b => ?_⟩
  obtain ⟨y,hy⟩ := h.shift_cross L x (Bath.total V (update σ i b)) (V i a - V i b)
    (V j c - V j (σ j)) (Bath.total k (update σ i b)) (k i a - k i b) (k j c - k j (σ j))
  apply le_trans _ (hv i j hij a b c (σ j) y)
  apply le_of_eq
  simp only [log_freq,shiftedU]
  rw [Bath.total_double V σ hij b b c,Bath.total_double k σ hij b b c,
    sub_self,sub_self,add_zero,add_zero,Bath.total_double V σ hij a b c,
    Bath.total_double k σ hij a b c,Bath.total_switch V σ i a b,Bath.total_switch k σ i a b]
  congr 1
  linarith only [hy]


end Exciton.Glaze
