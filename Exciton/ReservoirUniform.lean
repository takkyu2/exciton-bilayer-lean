module

public import Exciton.ReservoirDisk

/-! A uniform error depending only on the cell design and the prescribed field interval. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

variable {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
  {D : Data} {V ω δ η W : ℝ}

open Coupled
variable {v g d c₀ c₁ : ℝ}

def diskError (K L B H c c₀ : ℝ) (n : ℕ) :=
  chargeError K L B H c (fraction n c₀ * (K*ratio L B H)) (Real.sqrt (K*ratio L B H)/n)

theorem disk_limit (K L B H c : ℝ) (hc : 0 < c₀) :
    Tendsto (diskError K L B H c c₀) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := (Real.tendsto_sqrt_atTop.comp hn).const_mul_atTop hc
  have hf : Tendsto (fun n : ℕ => fraction n c₀) atTop (𝓝 0) := by
    simpa only [fraction,zero_add,Function.comp_def] using
      (hs.const_div_atTop (4:ℝ)).add (hn.const_div_atTop (2:ℝ))
  have he := (hf.mul_const (K*ratio L B H)).const_mul (3*Real.exp (2*c*Real.sqrt (K*ratio L B H))*c^2)
  have hu := ((hn.const_div_atTop (Real.sqrt (K*ratio L B H))).const_mul (3*c^3*L)).div_const 2
  simpa only [diskError,chargeError,mul_zero,zero_add,zero_mul,zero_div] using!
    (he.add hu).const_mul (Real.exp ((K+L^2)*(ratio L B H*c^2)))

namespace Cell
variable (h : Cell (tower n g) f q b B n V ω K L) (hw : Window n v g c₀ c₁ d)
include h hw

theorem tower_relative (ht : |2*g*v| ≤ H) :
    (tower n g).variance (2*g*v) / width f (2*g*v)^2 ≤
      fraction n c₀ * (K*ratio L B H) := by
  have hp := h.width_pos (2*g*v)
  have hn := hw.n_pos
  have hk := h.K_ge
  have ha := ratio_pos h.L_pos B H
  have he : (tower n g).variance (2*g*v) / (n:ℝ)^2 ≤ fraction n c₀ := by
    apply le_trans _ hw.spread_bound
    exact div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (sq_nonneg _)).trans
        (tower_var n hw.g_pos hw.v_pos.le hw.zone.cap)) (sq_nonneg _)
  have hu : (n:ℝ)^2 / width f (2*g*v)^2 ≤ K*ratio L B H := by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    exact h.compare.trans (mul_le_mul_of_nonneg_left (h.volume_le ht) hk)
  have hx := mul_le_mul he hu (by positivity)
    ((div_nonneg ((tower n g).var_nonneg _) (sq_nonneg _)).trans he)
  exact le_trans (le_of_eq (by field_simp)) hx

theorem reciprocal (ht : |2*g*v| ≤ H) :
    1 / width f (2*g*v) ≤ Real.sqrt (K*ratio L B H)/n := by
  have hp := h.width_pos (2*g*v)
  have hn := hw.n_pos
  rw [div_le_div_iff₀ hp hn,one_mul]
  exact (div_le_iff₀ hp).mp (h.core_ratio ht)

end Cell

end Reservoir

end Exciton
