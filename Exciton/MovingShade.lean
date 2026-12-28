module

public import Exciton.TangentWord
public import Exciton.ShadedRow

/-! Moving intervals have a limiting moment governed by the symmetric generator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}

variable {ω : Filter ℕ} {f g : ℕ → Mat I}

def sliver (A H : Mat I) (u : ℝ) (m : ℕ) :=
  exp (dt m • H) * (exp (u • H) * exp (dt m • A) * exp (-(u • H)))

theorem sliver_germ (hω : ω ≤ atTop) (A H : Mat I) {x : ℕ → ℝ} (hx : Tendsto x ω (𝓝 u)) :
    Germ ω (fun m => sliver A H (x m) m) (pushed A H u) := by
  have hi (m : ℕ) : exp (x m • H) * exp (-(x m • H)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  have hc : Continuous (fun x : ℝ => exp (x • H)) := by fun_prop
  have hd : Continuous (fun x : ℝ => exp (-(x • H))) := by fun_prop
  rw [pushed,add_comm]
  exact (germ_exp hω H).mul ((germ_exp hω A).move ((hc.tendsto _).comp hx)
    ((hd.tendsto _).comp hx) hi) hω

theorem moment_limit [Nonempty I] (hω : ω ≤ atTop) (hf : Germ ω f A) (k : ℕ) :
    Tendsto (fun m => shade (k*m) (f m)) ω
      (𝓝 (exp (((k+k:ℕ) : ℝ) • symmPart A)).trace.re) := by
  have h := Germ.limit hω (hf.mul hf.adj hω)
  have hc := ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp (h.pow k)
  have he : ((k+k:ℕ):ℝ) • symmPart A = k • (A + Aᴴ) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,symmPart]
    push_cast
    module
  rw [he,Matrix.exp_nsmul]
  exact hc.congr (fun m => by simp [shade,pow_mul',Function.comp_def])

end Ribbon

end Exciton
