module

public import Exciton.Ward
public import Exciton.Curvature

/-! Twist currents are entire matrix functions. Their real derivatives give the canonical response. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Expansion NormedSpace

open scoped Matrix.Norms.Operator
variable {X E : Type} [Fintype X] [DecidableEq X] {g : Net X E} {m : ℕ}

def speed (t a : ℝ) (z : ℂ) := phase t a z * a * Complex.I

def current (g : Net X E) (m : ℕ) (β : ℝ) (A B : E → ℝ) (z : ℂ) (e : E) :=
  β • (link m (g.dst e) (g.src e) (speed (g.amp e) (A e) z) (speed (g.amp e) (-B e) z) +
    link m (g.src e) (g.dst e) (speed (g.amp e) (-A e) z) (speed (g.amp e) (B e) z))

theorem charge_bond (g : Net X E) (m : ℕ) (β : ℝ) (A B : E → ℝ) (z : ℂ) (i : E)
    {u v : X → ℝ} (hu : u (g.dst i) - u (g.src i) = A i)
    (hv : v (g.dst i) - v (g.src i) = -B i) :
    bracket (charge m u v) (bond g m β A B z i) = current g m β A B z i := by
  have hu' := congrArg Neg.neg hu
  have hv' := congrArg Neg.neg hv
  rw [neg_sub] at hu' hv'
  rw [neg_neg] at hv'
  rw [bond,bracket_real,map_add,charge_link,charge_link,hu,hv,hu',hv']
  rfl

theorem current_off {A B : E → ℝ} (g : Net X E) (m : ℕ) (β : ℝ) (z : ℂ) {i : E}
    (ha : A i = 0) (hb : B i = 0) : current g m β A B z i = 0 := by
  simp [current,speed,ha,hb,link]

theorem phase_deriv (t a : ℝ) (z : ℂ) : HasDerivAt (phase t a) (speed t a z) z := by
  unfold speed phase
  simpa only [mul_one,mul_assoc] using
    (((hasDerivAt_id' z).const_mul (a * Complex.I)).cexp.const_mul (t:ℂ))

theorem bond_deriv (g : Net X E) (m : ℕ) (β : ℝ) (A B : E → ℝ) (s : ℝ) (i : E) :
    HasDerivAt (fun x : ℝ => bond g m β A B x i) (current g m β A B s i) s := by
  unfold bond current link
  have hs {f : ℝ → Mat (Sector X m)} {d : Mat (Sector X m)} (h : HasDerivAt f d s) :
      HasDerivAt (fun x => β • f x) (β • d) s := h.const_smul β
  apply hs
  apply HasDerivAt.fun_add <;> apply HasDerivAt.fun_add <;>
    exact (phase_deriv ..).comp_ofReal.smul_const _

theorem current_diff (g : Net X E) (m : ℕ) (β : ℝ) (A B : E → ℝ) (i : E) :
    Differentiable ℂ fun z : ℂ => current g m β A B z i := by
  unfold current link speed phase
  fun_prop

variable [Fintype E]

def currentSum (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) (z : ℂ) :=
  (exp (matrix g m U β A B z) * ∑ e, current g m β A B z e).trace

theorem currentSum_diff (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    Differentiable ℂ (currentSum g m U β A B) := by
  apply diff_trace.comp
  apply Differentiable.mul
  · apply diff_exp.comp
    unfold matrix bond link phase
    fun_prop
  exact Differentiable.fun_sum fun i _ => current_diff g m β A B i

theorem currentSum_real (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => Z g m U β (x • A) (x • B)) (currentSum g m U β A B s).re s := by
  have h : HasDerivAt (fun t : ℝ => matrix g m U β A B t) (∑ e, current g m β A B s e) s :=
    (HasDerivAt.fun_sum (fun e _ => bond_deriv g m β A B s e)).const_add _
  simpa only [matrix_real hg,currentSum,Z,heat] using pressure_re h

theorem currentSum_origin (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    (currentSum g m U β A B 0).re = 0 := by
  have h := currentSum_real hg m U β A B 0
  rw [Complex.ofReal_zero] at h
  have k := (currentSum_real hg m U β A B (-0)).comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  simp only [Function.comp_def,neg_zero,Complex.ofReal_zero,neg_smul,Z_even hg,mul_neg,mul_one] at k
  linarith [h.unique k]

theorem curvature_eq (hg : Proper g) (hm : m ≤ Fintype.card X) (U β : ℝ) (A B : E → ℝ) :
    curvature g m U β A B =
      -(deriv (currentSum g m U β A B) 0).re / Z g m U β 0 0 / β := by
  let f := fun x : ℝ => Z g m U β (x • A) (x • B)
  let w := fun x : ℝ => (currentSum g m U β A B x).re
  have hz (x : ℝ) : f x ≠ 0 := (Z_pos g hm ..).ne'
  have hf (x) : HasDerivAt f (w x) x := currentSum_real hg m U β A B x
  have hw : HasDerivAt w (deriv (currentSum g m U β A B) 0).re 0 := by
    simpa only [Complex.ofReal_zero] using
      ((currentSum_diff g m U β A B (↑(0:ℝ))).hasDerivAt.real_of_complex (z := 0))
  have h₀ : w 0 = 0 := by simp [w,currentSum_origin hg]
  have he : deriv (fun s : ℝ => free g m U β (s • A) (s • B)) =
      fun s => -(w s / f s) / β := by
    ext x
    exact (((hf x).log (hz x)).neg.div_const β).deriv
  have h₂ := ((hw.div (hf 0) (hz 0)).neg.div_const β).deriv
  simp only [Pi.neg_apply,Pi.div_apply] at h₂
  rw [curvature,he,h₂,h₀,zero_mul,sub_zero]
  have he₀ : Z g m U β 0 0 = f 0 := by simp [f]
  rw [he₀]
  have := hz 0
  congr 1
  field_simp

end Weak
end Exciton
