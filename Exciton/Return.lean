module

public import Exciton.CanonicalFlow
public import Exciton.Slabs

/-! Reduction of the fixed-density observables to a single scalar estimate for charge coefficients. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ} {z : Source}
variable {n : ℕ} {C : ℝ}

theorem array_wave (a : ι) (ha : 2*p ≠ q) (h U β : ℝ) (A B : Bond (period a q) N → ℝ)
    (s : ℝ) :
    wave (pairing a ha N).pairs (array a p q N h) (links a ha N) U β A B s =
      exp (β • (freeGen (pairing a ha N).pairs + remaining a ha h U (s • A) (s • B))) := by
  rw [wave,model,links,drive_real]
  rfl

theorem bare_heat (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)] (h U β : ℝ) :
    exp (β • bare a ha N h U) =
      exp (β • (freeGen (pairing a ha N).pairs + remaining a ha h U 0 0)) := by
  simpa only [Complex.ofReal_zero,zero_smul] using!
    (array_wave a ha h U β (N := N) 0 0 0)

theorem array_partition (a : ι) (hpq : p < q) (ha : 2*p ≠ q) (hn : ∀ i, 3 ≤ N i)
    (h U β : ℝ) (A B : Bond (period a q) N → ℝ)
    (hA : ∀ e ∉ face (period a q) N, A e = 0) (hB : ∀ e ∉ face (period a q) N, B e = 0)
    (s : ℝ) :
    let d := (pairing a ha N).pairs
    traceAt d 0 (wave d (array a p q N h) (links a ha N) U β A B s) =
      (Real.exp (β*offset d):ℂ) * Z (array a p q N h) (filling p N) U β (s • A) (s • B) := by
  dsimp only
  rw [array_wave]
  exact (formula a hpq ha hn h U β (s • A) (s • B)
    (fun e he => by simp [hA e he]) (fun e he => by simp [hB e he]) 0 0).1

theorem array_cluster_of_coefficient (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : 2000 ≤ β)
    (hc : CoefficientBound (qsum (pairing a ha N).pairs) (weights (bare a ha N h U) β) β C)
    (x y : Box (period a q) N) :
    ‖G (array a p q N h) (filling p N) U β 0 x y‖ ≤
      C * (256 / 4^distance (cell (period a q) N x) (cell (period a q) N y)) := by
  have hM : Moves (pairing a ha N).pairs (bare a ha N h U) 0 :=
    model_moves _ _ _ _ _ _ _ _
  have ht := transfer hM (by linarith : β ≠ 0) hc (Orbital.insertion _ x y)
    (B := 256 / 4^distance (cell (period a q) N x) (cell (period a q) N y)) (by positivity)
    (fun _ hz => array_decay a ha hi hh hu hb hz x y)
  rw [bare_heat] at ht
  have hf := formula a hpq ha hn h U β 0 0 (by simp) (by simp) x y
  have hz := Z_pos (array a p q N h) (filling_lt a hpq N).le U β 0 0
  have hne := mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos
    (β * offset (pairing a ha N).pairs)).ne') (Complex.ofReal_ne_zero.mpr hz.ne')
  rw [hf.2,norm_div,div_le_iff₀ (norm_pos_iff.mpr (ne_of_eq_of_ne hf.1 hne)),mul_comm]
  exact ht

theorem array_stiffness_of_coefficient (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hL : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : 2000 ≤ β)
    (hc : CoefficientBound (qsum (pairing a ha N).pairs) (weights (bare a ha N h U) β) β C)
    (hn : ∀ i, n ≤ N i) {r s : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    |stiffness (repeatCell _ N (pattern a p q 2 h)) (filling p N) U β r s| ≤
      Fintype.card (Box (period a q) N) * (C * ((links a ha N).card / 4^n)) := by
  let S := fun i => period a q i * N i
  have hg : Proper (array a p q N h) :=
    proper (fun i => (hL i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))) _
  have hm := (filling_lt a hpq N).le
  have hr' : ∀ i, |scaled S r i| ≤ 1 := scaled_le hr
  have hs' : ∀ i, |scaled S s i| ≤ 1 := scaled_le hs
  rw [stiffness_scaled _ hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply canonical_curvature hg hm (by linarith) (Real.exp_pos _)
    (array_partition a hpq ha hL h U β _ _ (twist hr').1 (twist hs').1)
  exact response_transfer hb (small_array a ha N hi hh hu)
    (fun i _ => seam_bound _ hr' i) (fun i _ => seam_bound _ hs' i)
    (array_sections a ha h hn _ _) hc

end Exciton.Cold
