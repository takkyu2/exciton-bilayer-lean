module

public import Exciton.ReservoirJensen

/-! Uniform bounds in a disk and on vertical lines in the same charge scale. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
open Coupled Desk Magnet
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {A : Mat X} {i j : X} {a t g v b u ε c : ℝ} {n : ℕ} {z : ℂ} {D : Data} {f : X → ℝ}
variable {T : Type} [Fintype T] {f₀ : T → Data} {δ : ℝ}

theorem disk_gaussian (hz : ‖z‖ ≤ 2) :
    1/3 ≤ ‖Complex.exp (z^2/4)‖ ∧ ‖Complex.exp (z^2/4)‖ ≤ 3 := by
  have hh : ‖z^2/4‖ ≤ 1 := by
    rw [norm_div,norm_pow,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.norm_real]
    norm_num
    nlinarith [norm_nonneg z]
  have ht := abs_le.mp ((Complex.abs_re_le_norm _).trans hh)
  rw [Complex.norm_exp]
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  refine ⟨le_trans ?_ (Real.exp_le_exp.mpr ht.1),(Real.exp_le_exp.mpr ht.2).trans he⟩
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) he

theorem Period.pair (h : Period D f₀ t 2 ε) (he : ε ≤ 1/24) (hz : ‖z‖ ≤ 2) :
    1/4 ≤ ‖normalized D f₀ t z‖ ∧ ‖normalized D f₀ t z‖ ≤ 4 := by
  have hh := h.2.1 z hz
  have hp := disk_gaussian hz
  constructor
  · rw [norm_sub_rev] at hh
    linarith [norm_le_norm_sub_add (Complex.exp (z^2/4)) (normalized D f₀ t z)]
  linarith [norm_le_norm_sub_add (normalized D f₀ t z) (Complex.exp (z^2/4))]

theorem Period.bank (h : Period D f₀ t 2 ε) (he : ε ≤ 1/24) (hx : |z.re| ≤ 2) :
    ‖bankPart f₀ t z‖ ≤ 4 :=
  (bank_le D f₀ t z).trans (h.pair he (by simpa using hx)).2

theorem Period.tree (h : Period D f₀ t 2 ε) (he : ε ≤ 1/24) (hz : ‖z‖ ≤ 2) :
    1/16 ≤ ‖D.centeredExp t (z / width f₀ t)‖ := by
  have hh := (h.pair he hz).1
  rw [separate,norm_mul] at hh
  linarith [hh.trans (mul_le_mul_of_nonneg_left (h.bank he
    ((Complex.abs_re_le_norm z).trans hz)) (norm_nonneg _))]

theorem Period.relative (h : Period D f₀ t 2 ε) (hz : ‖z‖ ≤ 2) :
    ‖normalized D f₀ t z / Complex.exp (z^2/4) - 1‖ ≤ 3*ε := by
  have hp := (disk_gaussian hz).1
  have hh := h.2.1 z hz
  rw [div_sub_one (Complex.exp_ne_zero _),norm_div,div_le_iff₀ (by linarith)]
  nlinarith [le_trans (norm_nonneg _) hh]

end Reservoir

end Exciton
