module

public import Exciton.ReservoirTail

/-! A single finite size threshold for the central approximation and all remaining number phases. -/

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

def Period (D : Data) (f : T → Data) (t c ε : ℝ) :=
  1 ≤ width f t ∧ Close D f t c ε ∧ Outer D f t

theorem full_period (K L B H c : ℝ) (hc : 0 ≤ c) (ha : 0 < c₀) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
        {b V ω g v c₁ d : ℝ},
      Cell (tower n g) f q b B n V ω K L → Window n v g c₀ c₁ d → |2*g*v| ≤ H →
      Period (tower n g) f (2*g*v) c ε := by
  filter_upwards [long K L B H 1,design K L B H c hc ha he,
    design K L B H (wall K L B H) (Real.sqrt_nonneg _) ha slack_pos] with n hn h₁ h₂
  intro T _ f q b V ω g v c₁ d h hw ht
  have hp := h.width_pos (2*g*v)
  have hu : 1 ≤ width f (2*g*v) := by
    have hh := (h.reciprocal hw ht).trans (show Real.sqrt (K*ratio L B H) / n ≤ 1 by
      rw [div_le_iff₀ hw.n_pos,one_mul]; simpa using hn)
    rwa [div_le_iff₀ hp,one_mul] at hh
  exact ⟨hu,h₁ h hw ht,h.outer ht hu (h₂ h hw ht)⟩

end Reservoir

end Exciton
