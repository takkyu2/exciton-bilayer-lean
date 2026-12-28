module

public import Exciton.FloeInterior

/-! Read the minimized height, its period, and the uniform bounds required before integration. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

variable {K₀ : Edge N → Edge N → ℝ} {D β γ : ℝ} {f₀ : ℂ → ℂ}

theorem joint_read (Q : ι → Arc) (G : ℂ → (Point N → ℝ) → ℝ)
    (hx : ξ ∈ Saddle.room) (hp : cleared p) :
    fixedFee Q G ξ p = jointFee Q G (sourceLine N ξ+p) - G ξ 0 := by
  have hf : physical (sourceLine N ξ+p) = physical p := by
    funext x a
    simp [physical,first,other,mainCol,sourceSlot]
  obtain ⟨hw,hb⟩ := signal_clear Q hp ξ
  unfold fixedFee jointFee feeOnWind sourceMix
  rw [hf,hw,hb]
  simp only [spread,layerSum,oneLayer,Saddle.clip_eq hx]
  ring

variable (b : Basin (spread G) K₀ (sizeR N) D)

def lowFee (Q : ι → Arc) (p : Wind N) :=
  feeOnWind Q p - b.low (radianMap N Q p)

theorem pick (Q : ι → Arc) (p : Wind N) :
    ∃ y : ℝ, |y| ≤ 1/4 ∧ fixedFee Q G y p = lowFee b Q p ∧
      ∀ x ∈ Saddle.room, sizeR N/16*(x-y)^2 ≤ lowFee b Q p - fixedFee Q G x p := by
  refine ⟨_,b.small (radianMap N Q p),rfl,fun x hx => ?_⟩
  rw [lowFee,fixedFee,sub_sub_sub_cancel_left]
  exact b.gap _ (Saddle.small hx)

theorem low_turn (hs : ∀ x : ℝ, |x| ≤ 1/4 → ∀ A e,
    spread G x (A+Pi.single e (2*π)) = spread G x A) (A : Edge N → ℝ) (e : Edge N) :
    b.low (A+Pi.single e (2*π)) = b.low A := by
  apply le_antisymm
  · exact (b.below _ (b.small A)).trans_eq (hs _ (b.small A) A e)
  exact (b.below _ (b.small _)).trans_eq (hs _ (b.small _) A e).symm

namespace Centered
variable (h : Centered G c)
include h

theorem bounded (Q : ι → Arc) : ∃ M, ∀ x : ℝ, |x| ≤ 1/4 → ∀ p,
    |fixedFee Q G x p| ≤ M := by
  obtain ⟨B,hB⟩ := (tame_fee N Q).2
  refine ⟨B+257*c*sizeR N + sizeR N,fun x hx p => ?_⟩
  have hh := abs_le.mp (h.near hx (radianMap N Q p))
  have hs : x^2 ≤ 1 := by nlinarith only [abs_le.mp hx]
  have hm : 0 ≤ sizeR N := Nat.cast_nonneg _
  rw [fixedFee,abs_le]
  constructor <;> linarith only [hh,abs_le.mp (hB p),mul_le_mul_of_nonneg_left hs hm,
    mul_nonneg hm (sq_nonneg x),hm]

theorem tame (b : Basin (spread G) K₀ (sizeR N) D) (hd : ∀ i, 10^21 ≤ (Q i).depth) :
    Tame (lowFee b Q) ∧ ∀ ξ ∈ Saddle.room, Tame (fixedFee Q G ξ) := by
  obtain ⟨M,hM⟩ := h.bounded Q
  constructor
  · apply max_tame (Φ:=fun x : Knots.zone => fixedFee Q G x.val)
      (fun x => h.fixed hd (in_zone.mp x.property)) (fun x => hM _ (in_zone.mp x.property))
    · exact fun p => ⟨⟨_,in_zone.mpr (b.small (radianMap N Q p))⟩,rfl⟩
    exact fun p x => sub_le_sub_left (b.below _ (in_zone.mp x.property)) _
  intro x hx
  have ht := hM x (Saddle.small hx)
  exact ⟨((h.fixed hd (Saddle.small hx)).uniform (by norm_num) ht).continuous,M,ht⟩

end Centered

end Exciton.Boreas.Vortex
