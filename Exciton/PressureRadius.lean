module

public import Exciton.Library

/-! A positive, temperature-independent radius fixed by one list of islands and one valence bound. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}
variable {κ Y : Type} [Fintype κ] (K : κ → Island Y U)

def hoppingRadius (γ b : ℝ) (d : ℕ) :=
  (1/2:ℝ) / (1 + 2*(2*b/γ)*↑(2*d) + premium (2*b/γ) b (2*d)*(d/γ))

theorem radius_pos (hγ : 0 < γ) (hb : 0 ≤ b) (d : ℕ) : 0 < hoppingRadius γ b d := by
  unfold hoppingRadius premium
  positivity

theorem radius_le (hγ : 0 < γ) (hb : 0 ≤ b) (ht : |t| ≤ hoppingRadius γ b d) :
    |t| ≤ 1 ∧ 2*(2*b/γ)*↑(2*d)*|t| ≤ 1/2 ∧ 0 ≤ fraction b γ d (2*d) t ∧
      fraction b γ d (2*d) t ≤ 1/2 := by
  let a := 2*(2*b/γ)*↑(2*d)
  let c := premium (2*b/γ) b (2*d)*(d/γ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 ≤ c := by unfold c premium; positivity
  have he : (1+a+c)*|t| ≤ 1/2 :=
    (le_div_iff₀' (show 0 < 1+a+c by positivity)).mp ht
  rw [show fraction b γ d (2*d) t = c * |t| by unfold fraction c; ring]
  have hm := mul_nonneg ha (abs_nonneg t)
  have hn := mul_nonneg hc (abs_nonneg t)
  exact ⟨by linarith,show a*|t| ≤ 1/2 by linarith [abs_nonneg t],hn,
    by linarith [abs_nonneg t]⟩

def radiusFor (d : ℕ) := hoppingRadius (thresholdOf K) (4*d) d

theorem radiusFor_pos (d : ℕ) : 0 < radiusFor K d :=
  radius_pos (threshold_pos K) (by positivity) d


end Embed

end Exciton
