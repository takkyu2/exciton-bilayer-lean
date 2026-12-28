module

public import Exciton.GaleInk
public import Exciton.VortUnits

/-! Recover the physical cosine insertion on the unit-period angle cube. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {z₀ : Row F → Lines N}


variable {Φ : ℝ → Wind N → ℝ} {C₀ : ℝ → ℝ} {M : List (Packet N)}


def lossFactor (y : Point N) (θ : Point N → ℝ) :=
  1 + (∑ x, (1-cos (θ x - θ (x+y)))) / Fintype.card (Point N)

theorem loss_cont (y : Point N) : Continuous (lossFactor y) := by
  unfold lossFactor; fun_prop

theorem gauge_pinned (ha : Coeff A) (hΛ : 0 < Λ) (y : Point N) (z : Lines N)
    (b : Point N → ι → ℝ) (t : Pinned N ℝ) :
    gaugeLoss A Λ y (lift A Λ (castLines z) b + 0 + pinnedMap N A Λ t) =
      lossFactor y (unitAngle t) := by
  rw [gaugeLoss,lossFactor,add_zero,add_comm _ (pinnedMap N A Λ t)]
  congr 2
  apply sum_congr rfl
  intro x _
  obtain ⟨k,hk⟩ := pairSignal_turn ha x (x+y) z b Λ
  rw [deficit_translate hΛ hk,deficit,pinnedMap_grad,pairSignal_grad ha,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,unitAngle,unitAngle]
  congr 2
  field_simp

omit [DecidableEq ι] in
theorem unit_cont (N : ι → ℕ) [∀ i, NeZero (N i)] : Continuous (unitAngle (N:=N)) :=
  continuous_pi fun x => continuous_const.mul (extend_cont x)

variable {C : Type} [Fintype C] (d : Ink ι C D R) {F₀ : Pinned N ℝ → ℝ}

theorem Ink.edge_mark (ha : Coeff A) (hΛ : 0 < Λ)
    (hz : d.edgeSum A Λ φ 0 F₀) (y : Point N) :
    d.edgeSum A Λ (inserted A Λ y φ) 0 (fun t => lossFactor y (unitAngle t) * F₀ t) := by
  refine ⟨((loss_cont y).comp (unit_cont N)).mul hz.1,fun t => ?_⟩
  refine ((hz.2 t).mul_left (lossFactor y (unitAngle t))).congr_fun fun u => ?_
  rw [Ink.edgeTest,Ink.edgeTest,inserted_shell]
  dsimp only
  rw [gauge_pinned ha hΛ,mul_left_comm]

theorem Ink.pair (hd : Fintype.card ι = 3) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : Extended Φ φ ψ C₀) (hz : d.edgeSum A Λ φ 0 F₀)
    (y : Point N) :
    (∫ t in cube (Free N), lossFactor y (unitAngle t) * F₀ t) ≤
      (1+1/800) * ∫ t in cube (Free N), F₀ t := by
  have h₀ := d.angle_sum hφ.least.1 hz
  have h₁ := d.angle_sum (inserted_cont hφ.least.1 ..) (d.edge_mark ha hc.positive hz y)
  rw [← h₁.tsum_eq,← h₀.tsum_eq]
  exact d.marked hd ha hc hb hw hφ y h₀.summable h₁.summable

end Exciton.Boreas.Vortex
