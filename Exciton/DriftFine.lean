module

public import Exciton.DriftLow

/-! A strict bound for the observable on every sufficiently fine unpinned mesh. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex.Drift
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open MeasureTheory Filter Topology Real
variable {W U : (Point N → ℝ) → ℝ} {θ : Point N → ℝ} {K ρ : ι → ℝ} {P : ι → ℕ}


theorem pinned_pos (hc : Continuous (fun t => W (unitAngle t))) (hp : ∀ θ, 0 < W θ) :
    0 < pinnedAvg W := by
  let S := Set.Icc (0:Pinned N ℝ) 1
  have hs : S.Nonempty := ⟨0,le_rfl,zero_le_one⟩
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn hs hc.continuousOn
  have hm : MeasureTheory.volume (cube (Free N)) = 1 := by
    simp [cube,volume_pi_pi,Real.volume_Ico]
  have hh := setIntegral_mono_on (μ:=MeasureTheory.volume) (f:=fun _ => W (unitAngle t))
    (integrableOn_const (by rw [hm]; norm_num)) (cube_int hc) (cube_meas _)
    (fun u hu => ht (cube_inside _ hu))
  rw [setIntegral_const,measureReal_def,hm,ENNReal.toReal_one,one_smul] at hh
  exact (hp _).trans_le hh

def Fine (y : Point N) (m : ℕ) (W : (Point N → ℝ) → ℝ) (c : ℝ) :=
  (∑ f, lossFactor y (gridAngle m f) * W (gridAngle m f)) ≤ c * ∑ f, W (gridAngle m f)

theorem fine_limit (h : Invariant W) (hc : Continuous (fun t => W (unitAngle t)))
    (hp : ∀ θ, 0 < W θ) (y : Point N)
    (hh : pinnedAvg (fun θ => lossFactor y θ * W θ) ≤ (1+1/800)*pinnedAvg W) :
    ∀ᶠ m : ℕ in atTop, Fine y m W (1+1/400) := by
  have h₁ : Invariant (fun θ => lossFactor y θ * W θ) :=
    fun θ a k => congrArg₂ (· * ·) (loss_invariant y θ a k) (h θ a k)
  have h₂ := grid_limit h₁ (((loss_cont y).comp (unit_cont N)).mul hc)
  have h₃ := (grid_limit h hc).const_mul (1+1/400)
  have h₄ : pinnedAvg (fun θ => lossFactor y θ * W θ) < (1+1/400)*pinnedAvg W :=
    by linarith only [hh,pinned_pos hc hp]
  filter_upwards [h₂.eventually_lt h₃ h₄,eventually_gt_atTop 0] with m hm hm'
  rw [gridAvg,gridAvg,← mul_div_assoc] at hm
  exact ((div_lt_div_iff_of_pos_right (by positivity)).mp hm).le

open Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c D : ℝ} {K₀ : Edge N → Edge N → ℝ}

theorem low_fine (w : CoolingData K) (hd : Fintype.card ι = 3)
    (hb : broad N) (hw : regular N) (h : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (P : ι → ℕ) (y : Point N) :
    ∀ᶠ m : ℕ in atTop, Fine y m (lowWeight K P b.low) (1+1/400) :=
  fine_limit (low_invariant h b K P) (low_continuous w h b P) (fun _ => exp_pos _) y
    (w.pair hd hb hw h b P y)

end Exciton.Boreas.Vortex.Drift
