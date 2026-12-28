module

public import Exciton.FluxLoop

/-! Strict curvature separation whenever a directed loop carries flux. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Spread Weak
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {A : E → ℝ} {x y z : X}
variable {a : ℝ}

theorem terminal (hg : Proper g) (hv : m < Fintype.card X)
    (hu : 0 < U) (hb : 0 < β) (he : curvature g m U β A A = curvature g m U β A (-A))
    (M : ℝ → Mat (Fixed X m)) (h : retain g m U β A M) :
    deriv (fun s => (exp (β • path g m U A s) * M s).trace) 0 = 0 := by
  let _ := fixed_nonempty hv.le
  have h₀ := energy_eq hg hv.le U hb A
  rw [he,sub_self,mul_zero] at h₀
  have hs := (h _ (Null.initial (path_smooth ..) hu h₀)).zero _ (.done hb)
  simpa only [signal_eq,one_mul,mul_one] using hs

theorem cycle (hg : Proper g) (hm : 0 < m) (hv : m < Fintype.card X)
    (hu : 0 < U) (hb : 0 < β) (hxy : x ≠ y) (ha : a ≠ 0)
    (hw : retain g m U β A (fun s => mark a s • (O m x x - O m y y))) :
    curvature g m U β A A < curvature g m U β A (-A) := by
  refine lt_of_le_of_ne (curvature_le hg hv.le hu.le hb A) fun he => ?_
  let K := path g m U A
  let M := O m x x - O m y y
  let F := fun s => (exp (β • K s) * (M*M)).trace
  have hk := path_smooth g m U A
  have h : retain g m U β A (fun _ => M) := Retains.sub (number g m U β A x)
    (number g m U β A y) hk
  have hx : deriv F 0 = 0 := terminal hg hv hu hb he _ (Retains.mul h h)
  have hy := terminal hg hv hu hb he _ (Retains.mul hw h)
  have hz : deriv (fun s => mark a s * F s) 0 = 0 := by
    simpa only [F,K,M,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul] using hy
  have hf : ContDiff ℝ ∞ F := (traceLinearMap (Fixed X m) ℝ ℂ).toContinuousLinearMap.contDiff.comp
    ((thermal (hk.const_smul β)).mul contDiff_const)
  rw [((mark_deriv a).fun_mul (hf.differentiable (by simp) 0).hasDerivAt).deriv,
    hx,mul_zero,add_zero] at hz
  have hp : 0 < F 0 := square_pos hm hv hxy g U β A
  exact (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero)
    hp.ne') hz

end Winding

end Exciton
