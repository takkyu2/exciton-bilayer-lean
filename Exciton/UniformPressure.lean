module

public import Exciton.PressureRadius
public import Exciton.PortCount

/-! A canonical low-temperature comparison uniform in the volume for the microscopic graph. -/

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

/-- One list of strong graphs and one microscopic coordination bound work simultaneously
    for every packing size, canonical particle number, inverse temperature and phase. -/
theorem pressure_uniform (τ : T → κ) (e : Tiles K τ ≃ Z)
    (h : Crossing (repeatAt K τ e).label g) (hd : Cap (repeatAt K τ e).label g d)
    (hw : ∀ r, |g.amp r| ≤ 1) (θ : R → ℝ) (m : ℕ)
    (ht : |t| ≤ radiusFor K d) (he : 0 ≤ β) :
    let D := repeatAt K τ e
    let V := bundle (group D.label g) g θ
    let Z₀ := Exciton.Z (D.assemble g t) m U β (D.twist θ) (-(D.twist θ))
    let Z₁ := D.reducedZ h.graph V m β t
    let b : ℝ := 4*d
    let γ := thresholdOf K
    let r := Fintype.card (Pairs D.label g) * overhead (2*b/γ) b (2*d) * (β*t^2) * |t|
    let η := fraction b γ d (2*d) t
    0 ≤ η ∧ η ≤ 1/2 ∧ Real.exp (-r) * Z₁ (1+η) ≤ Real.exp (β*D.offset) * Z₀ ∧
      Real.exp (β*D.offset) * Z₀ ≤ Real.exp r * Z₁ (1-η) := by
  obtain ⟨ht',hr,hn,hs⟩ := radius_le (threshold_pos K) (show 0 ≤ (4:ℝ)*d by positivity) ht
  have hp := (repeatAt K τ e).pressure h.all θ (h.cap hd) (repeat_uniform K τ e)
    (by positivity) (h.scale hd hw) m ht' hr he
  have hh (k : ℕ) (b γ : ℝ) : β * (k * remainder b γ (2*d) t) =
      k * overhead (2*b/γ) b (2*d) * (β*t^2) * |t| := by
    rw [remainder,show |t|^3 = t^2*|t| by rw [pow_succ,sq_abs]]
    ring
  rw [hh] at hp
  exact ⟨hn,hs,hp⟩


end Embed

end Exciton
