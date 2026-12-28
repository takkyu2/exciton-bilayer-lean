module

public import Exciton.SunPrice

/-! A summation theorem for the two derivatives of the one-sided tail series. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


structure Second (f g u : ℝ → ℝ) (y : ℝ) : Prop where
  val : HasDerivAt f (g y) y
  slope : HasDerivAt g (u y) y
  cont : ContinuousAt u y

variable {f g v₁ : ℕ → ℝ → ℝ}

def series (f : ℕ → ℝ → ℝ) (y : ℝ) := ∑' k, f k y

def TailBound (f : ℕ → ℝ → ℝ) (R d : ℝ) :=
  ∀ k, ∀ y ∈ Set.Ioi (-1:ℝ), ‖f k y‖ ≤ major R d k

theorem TailBound.finite (hf : TailBound f R d) (hy : -1 < y) :
    HasSum (fun k => f k y) (series f y) :=
  ((has_major R d).summable.of_norm_bounded (fun k => hf k _ hy)).hasSum

theorem TailBound.cost (hf : TailBound f R d) (hy : -1 < y) :
    |series f y| ≤ 2*tax R d := by
  have he (k : ℕ) := abs_le.mp (show |f k y| ≤ _ from hf k _ hy)
  exact abs_le.mpr ⟨hasSum_le (fun k => (he k).1) (has_major R d).neg (hf.finite hy),
    hasSum_le (fun k => (he k).2) (hf.finite hy) (has_major R d)⟩

theorem TailBound.diff (hf : TailBound f R d) (hg : TailBound g R d)
    (hd : ∀ k y, HasDerivAt (f k) (g k y) y) (hy : -1 < y) :
    HasDerivAt (series f) (series g y) y :=
  hasDerivAt_tsum_of_isPreconnected (has_major R d).summable isOpen_Ioi isPreconnected_Ioi
    (fun k t _ => hd k t) hg hy (hf.finite hy).summable hy

theorem TailBound.c2 (hf : TailBound f R d) (hg : TailBound g R d) (hv : TailBound v₁ R d)
    (hd : ∀ k y, HasDerivAt (f k) (g k y) y) (he : ∀ k y, HasDerivAt (g k) (v₁ k y) y)
    (hc : ∀ k, Continuous (v₁ k)) (hy : -1 < y) :
    Second (series f) (series g) (series v₁) y := by
  refine ⟨hf.diff hg hd hy,hg.diff hv he hy,?_⟩
  have ht := continuousOn_tsum (fun i => (hc i).continuousOn) (has_major R d).summable hv
  exact ht.continuousAt (isOpen_Ioi.mem_nhds hy)

theorem Fine.terms (q : Fine R h n d x) (hm : 0 < m) (hm' : m ≤ n) :
    TailBound (part R h n m) R d ∧ TailBound (partD R h n m) R d ∧
    TailBound (partH R h n m) R d :=
  ⟨fun k _ hy => (q.control hm hm' k (le_of_lt hy)).1,
    fun k _ hy => (q.control hm hm' k (le_of_lt hy)).2.1,
    fun k _ hy => (q.control hm hm' k (le_of_lt hy)).2.2⟩

theorem Fine.regular (q : Fine R h n d x) (hm : 0 < m) (hm' : m ≤ n) (hy : -1 < y) :
    Second (series (part R h n m)) (series (partD R h n m)) (series (partH R h n m)) y := by
  obtain ⟨h₀,h₁,h₂⟩ := q.terms hm hm'
  exact h₀.c2 h₁ h₂ (part_deriv R h n m) (partD_deriv R h n m) (partH_cont R h n m) hy

end Exciton.Solis
