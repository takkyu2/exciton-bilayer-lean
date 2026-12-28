module

public import Exciton.OpalLocal

/-! A scalar covariance entry appended to the affine response graph. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {k : E → ℝ} {b' : E → E}

def Cornered (W B : E →ₗ[ℝ] E) (d c : ℝ) (H : E → E →ₗ[ℝ] E) (b b' : E → E) (k : E → ℝ) :=
  ∀ x y, 0 ≤ margin W B d c y (augment H b x y) + joined b' k y x

variable [FiniteDimensional ℝ E]

theorem margin_pair (hb : Fits W B d) {U V : ℝ → E} {J F : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt U (V r) r) (hj : ∀ r, HasDerivAt J (F r) r)
    (hm : ∀ r, 0 ≤ margin W B d c y (V r) + F r) (hst : s < t) :
    0 ≤ margin W B d c y ((t-s)⁻¹ • (U t-U s)) + (t-s)⁻¹*(J t-J s) := by
  let q := (t-s)⁻¹ • (U t-U s)
  let T := tangent W B d y q
  have hh (r) := (linear_deriv (hd r) T).fun_add (hj r)
  obtain ⟨r,_,he⟩ := exists_hasDerivAt_eq_slope (fun r => T (U r)+J r)
    (fun r => T (V r)+F r) hst (fun z _ => (hh z).continuousAt.continuousWithinAt) (fun z _ => hh z)
  have ht : T (V r)+F r = T q+(t-s)⁻¹*(J t-J s) := by
    rw [he]
    simp only [q,map_smul,map_sub,smul_eq_mul,div_eq_mul_inv]
    ring
  have hh' := hb.support (c:=c) y q (V r)
  change margin W B d c y (V r) ≤ margin W B d c y q + T (V r-q) at hh'
  rw [map_sub] at hh'
  change 0 ≤ margin W B d c y q + _
  linarith only [hh',hm r,ht]

end Exciton.Glaze
