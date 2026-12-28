module

public import Exciton.SquallPair

/-! A centered dip for infinite positive winding sums without differentiating under the sum. -/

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


variable {I : Type} {r : I → E} {b : I → ℝ} {Z : E → ℝ}

def BranchMass (f : E → ℝ) (r : I → E) (b : I → ℝ) (Z : E → ℝ) :=
  ∀ y, HasSum (fun i => b i * shell f (r i+y)) (Z y)

omit [InnerProductSpace ℝ E] in
theorem BranchMass.base (h : BranchMass f r b Z) (hb : ∀ i, 0 ≤ b i)
    (i : I) (hr : r i = 0) (he : b i = 1) : shell f 0 ≤ Z 0 := by
  have hs := h 0
  have hh := hs.summable.le_tsum i (fun j _ => mul_nonneg (hb j) (shell_pos ..).le)
  rw [hs.tsum_eq] at hh
  simpa only [hr,he,add_zero,one_mul] using hh

theorem Jet.winding {m : ℝ} (j : Jet f g H D) (hd : D ≤ 1/16)
    (h : BranchMass f r b Z) (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, dot (r i) (g 0) = 0)
    (hc : HasSum (fun i => b i * remnant (r i)) m)
    (hy : dot y (g 0) = 0) (hs : ‖y‖ ≤ 1/4) :
    Z y + Z (-y) ≤ (2-‖y‖^2/4) * Z 0 + (12 * ‖y‖^2 * shell f 0) * m := by
  refine hasSum_le (fun i => ?_) ((h y).add (h (-y)))
    (((h 0).mul_left (2-‖y‖^2/4)).add (hc.mul_left (12 * ‖y‖^2 * shell f 0)))
  simp only [add_zero,← sub_eq_add_neg]
  linarith only [mul_le_mul_of_nonneg_left (j.paired hd (hr i) hy hs) (hb i)]

theorem Jet.dip {m : ℝ} (j : Jet f g H D) (hd : D ≤ 1/16)
    (h : BranchMass f r b Z) (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, dot (r i) (g 0) = 0)
    (hc : HasSum (fun i => b i * remnant (r i)) m) (hm : m ≤ 1/96)
    (hz : shell f 0 ≤ Z 0) (hy : dot y (g 0) = 0) (hs : ‖y‖ ≤ 1/4) :
    Z y + Z (-y) ≤ (2-‖y‖^2/8) * Z 0 := by
  have ht := j.winding hd h hb hr hc hy hs
  have h₀ := shell_pos f 0
  linarith only [ht,mul_le_mul_of_nonneg_left hz (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ‖y‖^2 * shell f 0)]


end Exciton.Glaze
