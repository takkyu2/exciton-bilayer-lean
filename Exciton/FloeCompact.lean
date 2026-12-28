module

public import Exciton.FloeExtend

/-! Uniform finite twist suppression for the compact integral with an angle-dependent source minimizer. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

variable {K₀ : Edge N → Edge N → ℝ} {D β γ : ℝ} {f₀ : ℂ → ℂ}

variable {K ρ : ι → ℝ} {P : ι → ℕ}

theorem CoolingData.canonical (w : CoolingData K) (hd : 2 ≤ Fintype.card ι)
    (hb : broad N) (hw : regular N) (h : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (hn : torque N P K ρ ≤ (1/4:ℝ)^2) :
    compactZ P K ρ (-b.low) + compactZ P K (-ρ) (-b.low) ≤
      fallFactor (torque N P K ρ) * compactZ P K 0 (-b.low) := by
  have hi := h.extend b w.room
  rw [low_read] at hi
  have hh := w.tuned.cosine_canonical hd w.ratios w.low hb hw (low_period h b w.arcs)
    (low_cont h b w.room) hi ((torque_norm w.root N P ρ).le.trans hn)
  simp only [compact_identity w.root,load_neg,load_zero]
  rwa [torque_norm w.root] at hh

theorem factor_bound : fallFactor ((1/4:ℝ)^2) ≤ 2-1/130 := by
  norm_num [fallFactor,leakage]

theorem compact_nonneg (P : ι → ℕ) (K ρ : ι → ℝ) (F : (Edge N → ℝ) → ℝ) :
    0 ≤ compactZ P K ρ F :=
  MeasureTheory.integral_nonneg fun _ => (exp_pos _).le

theorem CoolingData.suppression (w : CoolingData K) (hd : 2 ≤ Fintype.card ι)
    (hb : broad N) (hw : regular N) (h : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (hn : torque N P K ρ = (1/4:ℝ)^2) :
    compactZ P K ρ (-b.low) + compactZ P K (-ρ) (-b.low) ≤
      (2-1/130) * compactZ P K 0 (-b.low) := by
  have hh := w.canonical hd hb hw h b hn.le
  rw [hn] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right factor_bound (compact_nonneg ..))

end Exciton.Boreas.Vortex
