module

public import Exciton.BeachSource
public import Exciton.VortRadian

/-! Translate an edge difference bound to a weighted column on the lifted space. -/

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

variable {z₁ z₂ : Wind N} {U₀ V₀ : Wind N → ℂ} {F₁ F₂ : ℕ → Finset (Point N)}
    {Z₁ : Set (Point N × ℕ)} {S : Finset (Point N)} {l₁ : List (Wind N)}
    {I : Type} [Fintype I] {Q : I → Wind N} {k₀ : I → ℝ}
    {G₁ : Wind N → Wind N} {H₁ : Wind N → Wind N →ₗ[ℝ] Wind N}

variable {u v : Point N → ℝ} {Q₀ : ι → Arc}
    {g₀ : (Edge N → ℝ) → ℝ} {U₁ V₁ : (Edge N → ℝ) → ℂ}
    {r₁ r₂ : Edge N → ℝ}

def SlopeControl (v : Point N → ℝ) (g : (Edge N → ℝ) → ℝ) :=
  ∀ b d, |g b - g d| ≤ ∑ e, v e.1 * |b e - d e|

def SupportedBy (v : Point N → ℝ) (p : Wind N) :=
  ∀ u, testing u → ∑ e : Edge N, (u e.1*v e.1)^2 ≤ 10^60 * ‖weight u p‖^2

theorem deep_radians (hd : ∀ i, 10^21 ≤ (Q₀ i).depth) (p : Wind N) :
    ∑ e, (radianMap N Q₀ p e)^2 ≤ 1/10^100 * ‖p‖^2 := by
  refine le_trans (b:=∑ e, 1/10^110 * (physicalMap N p e)^2) (sum_le_sum fun e _ => ?_) ?_
  · change (-(physicalMap N p e / (Q₀ e.2).scale))^2 ≤ _
    have hs := (Q₀ e.2).positive
    have he : (10:ℝ)^110 ≤ (Q₀ e.2).scale^2 := by
      rw [Arc.power]
      exact (show (10:ℝ)^110 ≤ ((10^21)^8)^2 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hd _) _) _)
    rw [neg_sq,div_pow,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) he
  rw [← mul_sum]
  linarith only [physical_sq p,sq_nonneg ‖p‖]

theorem SlopeControl.read (h : SlopeControl v g₀) (hs : SupportedBy v p)
    (hd : ∀ i, 10^21 ≤ (Q₀ i).depth) : ReadBound p (fun x => g₀ (radianMap N Q₀ x)) := by
  intro u hu x y
  refine (h _ _).trans ?_
  let a := fun e : Edge N => u e.1*v e.1
  let b := fun e => |radianMap N Q₀ (weight u⁻¹ (x-y)) e|
  have hb : ∑ e, b e ^ 2 ≤ 1/10^100 * ‖weight u⁻¹ (x-y)‖^2 := by
    simpa only [b,sq_abs] using deep_radians hd (weight u⁻¹ (x-y))
  have he (e : Edge N) : v e.1 * |radianMap N Q₀ x e - radianMap N Q₀ y e| = a e*b e := by
    unfold a b
    rw [radian_weight,map_sub,Pi.sub_apply,abs_mul,Pi.inv_apply,abs_of_pos (inv_pos.mpr (hu.1 _))]
    have := (hu.1 e.1).ne'
    field_simp
  simp_rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ a b).trans
    ((mul_le_mul (hs _ hu) hb (by positivity) (by positivity)).trans ?_)
  rw [mul_pow,mul_pow]
  linarith only [mul_nonneg (sq_nonneg ‖weight u p‖) (sq_nonneg ‖weight u⁻¹ (x-y)‖)]

end Exciton.Boreas.Vortex
