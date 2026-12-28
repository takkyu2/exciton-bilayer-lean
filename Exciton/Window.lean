module

public import Exciton.Residual

/-! Quantitative margins between the first harmonics, higher harmonics and the variance lower bound. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}

def lower (β M : ℝ) := M * Real.exp (-(101*β/100))
def upper (β M : ℝ) := M * Real.exp (-(99*β/100))
def peak (β M : ℝ) := M * Real.exp (-(91*β/100))

theorem lower_pos (β : ℝ) (hm : 0 < M) : 0 < lower β M := mul_pos hm (Real.exp_pos _)

theorem tiny_pos (β : ℝ) (hm : 0 < M) : 0 < tiny β M := by unfold tiny; positivity

theorem peak_eq (β M : ℝ) : peak β M = lower β M * Real.exp (β/10) := by
  rw [peak,lower,mul_assoc,← Real.exp_add]
  congr 2; ring

theorem peak_gain (hb : 2000 ≤ β) (hm : 0 < M) : 4 * lower β M ≤ peak β M := by
  rw [peak_eq,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (lower_pos β hm).le
  linarith [Real.add_one_le_exp (β/10)]

theorem tiny_gain (hb : 1000000000 ≤ β) (hm : 0 < M) : 100000 * tiny β M ≤ lower β M := by
  have h : 3600000 ≤ Real.exp (-(101*β/100) - (β/8-99*β/100)*2) := by
    linarith [Real.add_one_le_exp (-(101*β/100) - (β/8-99*β/100)*2)]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),
    mul_comm _ (2:ℝ),two_mul,Real.exp_add] at h
  unfold tiny lower
  linarith [mul_le_mul_of_nonneg_left h hm.le]

theorem opposite_small (hb : 0 ≤ β) (hm : 0 < M) :
    upper β M * Real.exp (-(β/10)) ≤ lower β M := by
  rw [upper,lower,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hm.le

theorem face_variance_scale {m r : ℝ} (hm : 0 ≤ m) (hb : 1000000000*r ≤ β)
    (hr : 1 ≤ r) :
    4 * peak β (8*r*m) ≤ m * Real.exp (-(β*(901/1000))) / 16384 := by
  have h : 524288*r ≤ Real.exp (-(β*(901/1000)) - -(91*β/100)) := by
    linarith [Real.add_one_le_exp (-(β*(901/1000)) - -(91*β/100))]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
  unfold peak
  linarith [mul_le_mul_of_nonneg_left h hm]

theorem series_positive [Nonempty J] (hp : ∀ i, 0 < p i) (q : J → Q)
    (b : Bool) (u v : ℝ) : 0 < series q p (axes b u v) := by
  apply Finset.sum_pos _ univ_nonempty
  intro i _
  apply mul_pos _ (hp i)
  rw [couple_axes]
  have he : cexp ((u:ℂ) * ↑(Orbital.read b (q i)) + v * ↑(Orbital.read (!b) (q i))) =
      ↑(Real.exp (u * (Orbital.read b (q i):ℝ) + v * ↑(Orbital.read (!b) (q i)))) := by
    simp [Complex.ofReal_exp]
  rw [he]
  exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩

theorem positive_eq_norm {z : ℂ} (h : 0 < z) : z = ↑‖z‖ := by
  obtain ⟨h₁,h₂⟩ := Complex.pos_iff.mp h
  have he := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h₂.symm)
  have hn : ‖z‖ = z.re :=
    (congrArg norm he.symm).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₁])
  rw [hn,he]

def FaceSpread (q : J → Q) (p : J → ℂ) (β M : ℝ) :=
  ∀ (b s : Bool) (u : ℝ),
    let z := faceSource β b s
    4 * peak β M * ‖series q p z‖ ≤ (spread q p b u z).re

structure Window (q : J → Q) (p : J → ℂ) (β M : ℝ) : Prop extends Tube q p β M where
  cold : 1000000000 ≤ β
  fluct : FaceSpread q p β M

end Exciton.Cold
