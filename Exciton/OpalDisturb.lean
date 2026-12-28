module

public import Exciton.OpalCost

/-! The translated signal, weighted by the change in density, is a relative perturbation. -/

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

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

theorem Beam.product_move (hu : Beam W P U α τ) (hh : Gentle W h α η) (w y x : E) :
    let V := fun z => (h z:ℂ)*U (z+w)
    ‖rest V (P y) y x‖ ≤ (η+τ)*α*‖W y‖*‖V x‖ := by
  obtain ⟨_,ht,hb⟩ := hh.traced
  intro V
  have him : rest V (P y) y x =
      pulse (fun z => (h z:ℂ)) y x * U (x+w) + (h x:ℂ)*rest U (P y) y (x+w) := by
    dsimp only [V,rest]
    rw [ht.complex.pulse_prod (hu.tone.translate w),pulse_translate]
    ring
  rw [him]
  apply (norm_add_le ..).trans
  dsimp only [V]
  rw [norm_mul,norm_mul,norm_mul,ht.pulse_complex,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg (hh.pos _)]
  linarith only [mul_le_mul_of_nonneg_right (hb y x) (norm_nonneg (U (x+w))),
    mul_le_mul_of_nonneg_left (hu.move y (x+w)) (hh.pos x)]

theorem Beam.shift (hu : Beam W P U α τ) (e : Lit W f) (hw : DualBound W w (10*α))
    (ha : 0 < α) (ht : 0 ≤ τ) (hs : τ ≤ 1/1000000) :
    Relative W P U (shiftedCost f w U) α τ (1/1000) := by
  have hh := e.change hw ha
  have hv : Toned (shiftedCost f w U) :=
    (Classical.choose_spec hh.traced).1.complex.prod (hu.tone.translate w)
  refine ⟨hu,hv,by norm_num,by norm_num,fun q y x => ?_⟩
  let V := shiftedCost f w U
  rw [rest_residual hu.tone hv]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  have he : ‖q‖*‖U x‖ ≤ ‖residual U V q x‖+‖V x‖ := by
    rw [← norm_mul,add_comm]
    refine (le_of_eq ?_).trans (norm_sub_le ..)
    rw [residual,sub_sub_cancel]
  have hm : ‖rest V (P y) y x‖ ≤ (1/1200+τ)*α*‖W y‖*‖V x‖ := hu.product_move hh w y x
  change ‖rest V _ _ _‖ + _ ≤ (τ*‖residual U V q x‖+1/1000*‖V x‖)*_
    *‖W y‖
  linarith only [hm,mul_le_mul_of_nonneg_left (hu.move y x) (norm_nonneg q),
    mul_le_mul_of_nonneg_right he (show 0 ≤ τ*α*‖W y‖ by positivity),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ α*‖W y‖*‖V x‖ by positivity),
    show 0 ≤ α*‖W y‖*‖V x‖ by positivity]

end Exciton.Glaze
