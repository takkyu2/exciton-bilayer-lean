module

public import Exciton.FloeValue

/-! Construct the bounded perturbation with site-dependent sources from the local angular layers. -/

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

theorem Centered.extend (h : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (hd : ∀ i, 10^21 ≤ (Q i).depth) :
    Extended (fixedFee Q G) (lowFee b Q) (jointFee Q G) (fun x => G x 0) := by
  obtain ⟨h₁,h₂⟩ := h.tame b hd
  obtain ⟨h₃,h₄⟩ := h.joint hd
  refine ⟨⟨sizeR_one N,h₁,h₂,?_,fun _ hx => h.fixed hd (Saddle.small hx),
    fun q => ?_,pick b Q,fun _ _ hx hp _ => h.floor Q hx hp⟩,h₃,h₄,
    h.base.mono (fun _ hx => in_zone.mpr (Saddle.small hx)),
    fun _ _ hx hp _ => h.ceiling hx hp,?_,fun _ hx hh => h.up Q hx hh,
    fun _ hx _ hp => joint_read Q G hx hp⟩
  · exact fun x hx => fixed_even (h.periodic x (Saddle.small hx)) (h.even x (Saddle.small hx)) Q
  · constructor
    · exact (continuousOn_const.sub (b.cont (radianMap N Q q))).neg
    intro x t hx ht
    unfold fixedFee
    linarith only [b.well x t hx ht (radianMap N Q q)]
  intro x hx y hy q
  have he := h.change (Saddle.small hx) (Saddle.small hy) (radianMap N Q q)
  unfold fixedFee
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp (le_refl |G x 0-G y 0|)]

theorem low_read {b : Basin (spread G) K₀ (sizeR N) D} (Q : ι → Arc) :
    lowFee b Q = liftedFee Q (fun y => -b.low (inRadians Q y)) := by
  funext p; exact sub_eq_add_neg _ _

theorem low_cont (h : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (hd : ∀ i, 10^21 ≤ (Q i).depth) :
    Continuous (fun y : Point N → ι → ℝ => -b.low (inRadians Q y)) := by
  apply read_cont
  have he : readFee (fun y => -b.low (inRadians Q y)) = fun p => lowFee b Q p - feeOnWind Q p := by
    funext p
    change -b.low (radianMap N Q p) = _
    rw [lowFee]
    ring
  rw [he]
  exact (h.tame b hd).1.1.sub (fee_smooth Q).continuous

theorem low_period (h : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (Q : ι → Arc) : repeats Q (fun y => -b.low (inRadians Q y)) :=
  radian_periodic (F:=fun A => -b.low A) Q (fun A e => congrArg Neg.neg (low_turn b h.shift A e))

end Exciton.Boreas.Vortex
