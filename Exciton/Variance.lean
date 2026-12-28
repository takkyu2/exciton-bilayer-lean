module

public import Exciton.GaugeMoment
public import Exciton.Summing
public import Exciton.Cheap
public import Exciton.Paired
public import Exciton.Reversal

/-! At both faces of a smaller source strip, fluctuations dominate the number of cells times a fixed activated weight. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}

theorem model_overlap (hs : Small g Ω U) (hb : 2000 ≤ β) {s : Bool}
    (hx : d.high x = s) (hc : cost d x = 1) (b : Bool) :
    let W := shifted d (model d g Ω U 0 0 0 1) β (faceSource β b s)
    toll β * (‖partition W β‖/2) ≤ overlap (exp ((β/2) • W)) (x,b) := by
  let h := face_strip (by linarith : 0 ≤ β) b s
  apply overlap_lower (face_hermitian (model_adj ..) d β b s) (by linarith)
    (hs.control (within_zero _) hb h d).2
  rw [model,base_plus,← rate_face hx hc (by linarith : β ≠ 0) b,defect_eq]
  exact (hs.mild (within_zero _) d _ (x,b) true).neg

theorem source_bounds (hs : Small g Ω U) (hb : 2000 ≤ β) (hz : Strip β z) (d : Pairing X) :
    let p := weights (model d g Ω U 0 0 0 1) β
    series (qsum d) p z ≠ 0 ∧ ∀ b, ‖mean (qsum d) p b z‖ ≤ 4 * Fintype.card X := by
  have ht := hs.control (within_zero _) hb hz d
  have hm := model_moves d g Ω U 0 0 0 1
  have hn : β ≠ 0 := by linarith
  dsimp only
  rw [series_partition hm hn]
  refine ⟨ht.1,fun b => ?_⟩
  rw [mean,series_partition hm hn,← count_trace hm hn,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr ht.1),mul_comm]
  exact (count_cost _ d b).insert ht.2 (by linarith)

section
open Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h : ℝ}

theorem cross_row (a : ι) (ha : 2*p ≠ q) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : 2000 ≤ β) (hz : Strip β z)
    (v : Point N → Box (period a q) N) (hv : ∀ i, cell (period a q) N (v i) = i)
    (b : Bool) (j : Point N) :
    let W := shifted (pairing a ha N).pairs (bare a ha N h U) β z
    let P := exp ((β/2) • W)
    (∑ k, ‖(contrast P (v j,b) * contrast P (v k,b)).trace‖) ≤ 4096 * ‖partition W β‖ := by
  let W := shifted (pairing a ha N).pairs (bare a ha N h U) β z
  let Z := ‖partition W β‖
  have hj : distance j (cell (period a q) N (v j)) = 0 := by rw [hv,distance_same]
  calc
    _ ≤ ∑ k, Z * (64 * (1/4:ℝ)^distance j k) := by
      refine sum_le_sum fun k _ => ?_
      have ht := (levels a ha j h).cross (u := (v j,b)) hj (v k,b)
        (small_array a ha N hi hh hu) (within_zero _) hb hz
      simpa only [hv,div_pow,one_pow,← mul_div_assoc,mul_one] using! ht
    _ ≤ 4096 * Z := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      have hn : 0 ≤ Z := norm_nonneg _
      linarith [mul_le_mul_of_nonneg_left (sum_metric hi j) hn]

theorem array_variance (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (N : ι → ℕ) [∀ i, NeZero (N i)] (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : 2000 ≤ β) (b s : Bool) (r : ℝ) :
    let Q := qsum (pairing a ha N).pairs
    let p₀ := weights (bare a ha N h U) β
    let z := faceSource β b s
    Fintype.card (Point N) * ‖series Q p₀ z‖ * Real.exp (-(β*damping)) / 16384 ≤
      (spread Q p₀ b r z).re := by
  let d := (pairing a ha N).pairs
  let z := faceSource β b s
  let W := shifted d (bare a ha N h U) β z
  have hm : Moves d (bare a ha N h U) 0 := model_moves _ _ _ _ _ _ _ _
  have hW : W.IsHermitian := face_hermitian (model_adj _ _ _ _ _ _) d β b s
  choose v hv hs hc using fun j : Point N => cell_mode a hp hpq ha j s
  have hn : β ≠ 0 := by linarith
  dsimp only
  rw [series_partition hm hn,← gauge_trace hm hn _ b s r]
  exact fluctuation hW (gauge_hermitian d b s r) (gauge_comm hm β z b s r)
    (fun j => (v j,b)) (fun j => gauge_bracket (hs j) b r)
    (fun j => model_overlap (small_array a ha N hi hh hu) hb (hs j) (hc j) b)
    (cross_row a ha hi hh hu hb (face_strip (by linarith) b s) v hv b)

end

end Exciton.Cold
