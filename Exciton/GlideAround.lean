module

public import Exciton.GlideMinimum
public import Exciton.GlideSchwarz

/-! Recentering the normalized generating function at a real stationary point. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def turn (M x : ℝ) (z : ℂ) := Complex.exp (M*x*z/2+M*z^2/4)

def around (f : ℂ → ℂ) (M x : ℝ) (z : ℂ) :=
  f (x+z) / f x / turn M x z

theorem shift_gauss (M x : ℝ) (z : ℂ) :
    gauss M (x+z) = gauss M x * turn M x z := by
  rw [gauss,gauss,turn,← Complex.exp_add]
  congr 1
  ring

theorem ratio_gauss (M x : ℝ) (z : ℂ) :
    around f M x z = (f (x+z) / gauss M (x+z)) / (f x / gauss M x) := by
  rw [around,shift_gauss]
  have hp : gauss M x ≠ 0 := Complex.exp_ne_zero _
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  field_simp

theorem slope_around (ha : HasDerivAt f 0 (x:ℂ)) (hn : f x ≠ 0) (M : ℝ) :
    HasDerivAt (around f M x) (-(M*x/2:ℂ)) 0 := by
  have hh : HasDerivAt (fun z : ℂ => f (x+z)) 0 0 := by
    have ht : HasDerivAt f 0 ((x:ℂ)+0) := by simpa using ha
    simpa [Function.comp_def] using ht.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add (x:ℂ))
  have ht : HasDerivAt (turn M x) (M*x/2:ℂ) 0 := by
    unfold turn
    have hq := hasDerivAt_id' (0:ℂ)
    simpa using (((hq.const_mul ((M:ℂ)*x)).div_const 2).add
      (((hq.pow 2).const_mul (M:ℂ)).div_const 4)).cexp
  have hn' : turn M x 0 = 1 := by simp [turn]
  unfold around
  simpa [hn',hn,Pi.div_def] using
    (hh.div_const (f x)).div ht (by rw [hn']; exact one_ne_zero)

end Glide

end Exciton
