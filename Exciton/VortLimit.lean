module

public import Exciton.VortConvol

/-! Uniform logarithmic errors multiply compact angle masses by at most the exponential of the error. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

variable {Q : ι → Arc} {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open Glaze
variable {y₀ : Point N → ι → ℝ} {u : Lines N × Coloring N (Tones Q)}

variable {W : (Point N → ι → ℝ) → ℝ} {c : ι → ℝ}

open MeasureTheory Topology Filter
variable {b : ContDiffBump (0 : Wind N)} {β γ ε : ℝ} {U : (Point N → ι → ℝ) → ℝ}

theorem angle_integrable (h : Continuous W) (Q : ι → Arc) (c : ι → ℝ) :
    IntegrableOn (fun t => angleFactor Q W (angleMap Q c t)) (cube (Free N)) :=
  cube_int ((factor_cont Q h).comp (angle_cont _ _))

theorem mass_compare (h : Continuous W) (g : Continuous U) (hε : ∀ y, U y - W y ≤ ε)
    (Q : ι → Arc) (c : ι → ℝ) : angleMass Q W c ≤ exp ε * angleMass Q U c := by
  rw [angleMass,angleMass,← integral_const_mul]
  refine integral_mono (angle_integrable h Q c) ((angle_integrable g Q c).const_mul _) ?_
  intro t
  simp only [angleFactor,← exp_add,exp_le_exp]
  linarith only [hε (angleMap Q c t)]

theorem mass_pass {k : ℝ} (hk : 0 ≤ k) (h : Continuous W)
    (hh : ∀ ε > (0:ℝ), ∃ U, Continuous U ∧ (∀ y, |U y - W y| ≤ ε) ∧
      angleMass Q U c + angleMass Q U (-c) ≤ k * angleMass Q U 0) :
    angleMass Q W c + angleMass Q W (-c) ≤ k * angleMass Q W 0 := by
  have ht : Tendsto (fun ε => exp ε * (k * (exp ε * angleMass Q W 0))) (𝓝[>] (0:ℝ))
      (𝓝 (k * angleMass Q W 0)) := by
    simpa using (show Continuous (fun ε => exp ε * (k * (exp ε * angleMass Q W 0))) by
      fun_prop).continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨U,hu,h₁,h₂⟩ := hh ε hε
  have hf := mass_compare h hu (fun y => (abs_le.mp (h₁ y)).2) Q
  have hg := mass_compare hu h (ε:=ε) (fun y => by linarith only [(abs_le.mp (h₁ y)).1]) Q 0
  refine (add_le_add (hf c) (hf (-c))).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left hg hk)) (exp_pos _).le

end Exciton.Boreas.Vortex
