module

public import Exciton.FlakeJet

/-! Projection and translation of a potential in the presence of the quadratic reference energy. -/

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

variable {I : Type} [Fintype I] {U : I → E → ℝ} {G : I → E → E}
    {J : I → E → E →ₗ[ℝ] E} {ρ : I → ℝ} {q : I → E}


def shiftU (L : E →ₗ[ℝ] E) (f : E → ℝ) (v : E) (b : ℝ) (x : E) :=
  f (L x+v) + dot v (L x) + (‖v‖^2/2+b)

def shiftG (L : E →ₗ[ℝ] E) (g : E → E) (v x : E) := L (g (L x+v)+v)

def shiftH (L : E →ₗ[ℝ] E) (H : E → E →ₗ[ℝ] E) (v x : E) :=
  L.comp ((H (L x+v)).comp L)

structure Mirror (L : E →ₗ[ℝ] E) : Prop where
  symm : ∀ x y, dot x (L y) = dot (L x) y
  bound : ∀ x, ‖L x‖ ≤ ‖x‖

theorem Frame.mirror {l : List E} (h : Frame l) : Mirror (cap l) :=
  ⟨cap_symm l,h.cap_bound⟩

theorem shift_line (L : E →ₗ[ℝ] E) (x y v : E) (s : ℝ) :
    L (x+s • y) + v = L x+v+s • L y := by rw [map_add,map_smul]; abel

theorem Mirror.value (h : Mirror L) (j : Jet f g H D) (v x y : E) (b s : ℝ) :
    HasDerivAt (fun t : ℝ => shiftU L f v b (x+t • y))
      (dot y (shiftG L g v (x+s • y))) s := by
  have ht := ((hasDerivAt_id' s).mul_const (dot v (L y))).const_add (dot v (L x))
  rw [one_mul] at ht
  simp only [shiftU,shiftG,shift_line]
  rw [h.symm y,map_add,dot_swap (L y) v]
  have he (t : ℝ) : dot v (L (x+t • y)) = dot v (L x) + t * dot v (L y) := by
    rw [map_add,map_smul,map_add,map_smul,smul_eq_mul]
  simp only [he]
  exact ((j.value (L x+v) (L y) s).fun_add ht).add_const _

theorem Mirror.shift [FiniteDimensional ℝ E] (h : Mirror L) (j : Jet f g H D) (v : E) (b : ℝ) :
    Jet (shiftU L f v b) (shiftG L g v) (shiftH L H v) D := by
  refine ⟨fun x y => h.value j v x y b,fun x y s => ?_,fun x y w => ?_,fun x y w => ?_,
    j.nn,fun x y => ?_⟩
  · simp only [shiftG,shiftH,shift_line,LinearMap.comp_apply]
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      ((j.slope (L x+v) (L y) s).add_const v)
  · simp only [shiftH,shift_line,LinearMap.comp_apply]
    exact L.continuous_of_finiteDimensional.comp (j.cont _ _ _)
  · simp only [shiftH,LinearMap.comp_apply,h.symm]
    exact j.symm _ _ _
  simp only [shiftH,LinearMap.comp_apply]
  exact (h.bound _).trans ((j.bound _ _).trans (mul_le_mul_of_nonneg_left (h.bound y) j.nn))

theorem shift_shell (hx : L x = x) (f : E → ℝ) (v : E) (b : ℝ) :
    shell (shiftU L f v b) x = Real.exp (-b) * shell f (x+v) := by
  rw [shell,shiftU,hx,shell,← Real.exp_add,norm_add_sq_real,dot_swap]
  change Real.exp (_-(_+inner ℝ x v+_)) = _
  congr 1
  ring


end Exciton.Glaze
