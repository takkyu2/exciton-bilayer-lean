module

public import Exciton.FlexibleProduct

/-! First-order composition under a varying similarity and reflection. -/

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

omit [Fintype I] in
theorem Germ.near (hf : Germ ω f A) (hω : ω ≤ atTop) : Tendsto f ω (𝓝 1) := by
  have hd := (dt_pos.mono_left hω).mono_right nhdsWithin_le_nhds
  unfold Germ at hf
  have hh := (hd.smul hf).add_const (1 : Mat I)
  rw [zero_smul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [Eventually.filter_mono hω (eventually_gt_atTop (0:ℕ))] with n hn
  rw [smul_smul,dt,inv_mul_cancel₀ (by positivity),one_smul,sub_add_cancel]

theorem Germ.mul (hf : Germ ω f A) (hg : Germ ω g B) (hω : ω ≤ atTop) :
    Germ ω (fun n => f n * g n) (A+B) := by
  have hv := hg.near hω
  unfold Germ at *
  have he := (hf.mul hv).add hg
  rw [Matrix.mul_one] at he
  refine he.congr fun n => ?_
  simp only [Matrix.smul_mul,← smul_add,Matrix.sub_mul,Matrix.one_mul,sub_add_sub_cancel]

omit [Fintype I] in
theorem Germ.adj (hf : Germ ω f A) :
    Germ ω (fun n => (f n)ᴴ) Aᴴ := by
  unfold Germ at *
  simpa only [star_eq_conjTranspose,conjTranspose_smul,star_trivial,conjTranspose_sub,
    conjTranspose_one] using hf.star

theorem Germ.move (hf : Germ ω f A) {F G : ℕ → Mat I}
    (hF : Tendsto F ω (𝓝 B)) (hG : Tendsto G ω (𝓝 C)) (hi : ∀ n, F n * G n = 1) :
    Germ ω (fun n => F n * f n * G n) (B*A*C) := by
  unfold Germ at *
  refine ((hF.mul hf).mul hG).congr fun n => ?_
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hi]

theorem germ_exp (hω : ω ≤ atTop) (A : Mat I) :
    Germ ω (fun n => exp (dt n • A)) A := by
  have he : HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const A (0:ℝ)
  exact (first_order he (by simp)).mono_left hω

end Ribbon

end Exciton
