module

public import Exciton.SunLog

/-! Identification of both intrinsic derivatives of the periodic cosine correction on the whole line. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


theorem get_turn (hL : 0 < L) (t : ℝ) : ∃ k : ℤ, t + k • L ∈ Set.Icc 0 L := by
  refine ⟨-⌊t/L⌋,?_⟩
  have h₁ := (le_div_iff₀ hL).mp (Int.floor_le (t/L))
  have h₂ := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t/L))
  rw [zsmul_eq_mul,Int.cast_neg,Set.mem_Icc]
  constructor <;> linarith

theorem Fine.global (q : Fine R h n d x) (y : ℝ) :
    Second (correction R h n) (deriv (correction R h n))
      (deriv (deriv (correction R h n))) y ∧
    |deriv (deriv (correction R h n)) y| ≤ Solis.error R h d n := by
  obtain ⟨k,hk⟩ := get_turn (period_pos q.pos) y
  let a := k • period R
  have he : y+a ∈ Solis.window R := ⟨by linarith only [hk.1],by linarith only [hk.2]⟩
  have hu : ∀ᶠ t in 𝓝 y, t+a ∈ Solis.window R :=
    (continuousAt_id.add continuousAt_const) (isOpen_Ioo.mem_nhds he)
  have hv : correction R h n =ᶠ[𝓝 y] fun t => loc R h n (t+a) := by
    filter_upwards [hu] with t ht
    exact ((q.periodic.zsmul k) t).symm.trans (q.form ht)
  have ht := intrinsic hv (g:=fun t => locD R h n (t+a)) (p:=fun t => locH R h n (t+a))
    (hu.mono fun t ht => (q.loc2 ht).move a)
  exact ⟨ht.1,by rw [ht.2]; exact q.locH_le hk⟩

theorem Fine.smooth (q : Fine R h n d x) :
    Continuous (deriv (deriv (correction R h n))) :=
  continuous_iff_continuousAt.mpr fun t => (q.global t).1.cont

end Exciton.Solis
