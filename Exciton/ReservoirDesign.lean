module

public import Exciton.ReservoirUniform

/-! Compact convergence for every compatible geometry once the arm length is fixed sufficiently large. -/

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

def Close (D : Data) (f : T → Data) (t c ε : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ c → ‖normalized D f t z - Complex.exp (z^2/4)‖ ≤ ε

theorem long (K L B H a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * Real.sqrt (K*ratio L B H) ≤ n := by
  exact (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)

theorem comparison (h : Cell (tower n g) f q b B n V ω K L) (hw : Window n v g c₀ c₁ d)
    (ht : |2*g*v| ≤ H) (hc : 0 ≤ c)
    (hn : c*(2*L)*Real.sqrt (K*ratio L B H) ≤ n) (he : diskError K L B H c c₀ n ≤ ε) :
    Close (tower n g) f (2*g*v) c ε := by
  have hl := h.L_pos
  have hu : c*(2*L) ≤ width f (2*g*v) := by
    have hp := h.width_pos (2*g*v)
    have hr := h.core_ratio ht
    have hh := (div_le_iff₀ hp).mp hr
    apply le_of_mul_le_mul_right _ hw.n_pos
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      (by linarith [mul_le_mul_of_nonneg_left hn hp.le])
  intro z hz
  exact (h.central ht hz hu (h.tower_relative hw ht) (h.reciprocal hw ht)).trans he

theorem design (K L B H c : ℝ) (hc : 0 ≤ c) (ha : 0 < c₀) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
        {b V ω g v c₁ d : ℝ},
      Cell (tower n g) f q b B n V ω K L → Window n v g c₀ c₁ d → |2*g*v| ≤ H →
      Close (tower n g) f (2*g*v) c ε := by
  filter_upwards [long K L B H (c*(2*L)),(disk_limit K L B H c ha).eventually
    (gt_mem_nhds he)] with n hn hr
  intro T _ f q b V ω g v c₁ d h hw ht
  exact comparison h hw ht hc hn (le_of_lt hr)

end Reservoir

end Exciton
