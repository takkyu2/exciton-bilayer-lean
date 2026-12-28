module

public import Exciton.BeachHaze

/-! The two local tails fit into a column supported exactly at the two endpoints. -/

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

theorem point_floor (u : Point N → ℝ) (ho : o = x ∨ o = y) :
    (u o)^2 ≤ 10^30 * ‖weight u (pointSource x y)‖^2 := by
  rw [pointSource,stem_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ o)) (by norm_num))
  rw [ite_eq_left ho]
  exact le_of_eq (by ring)

theorem haze_support (hd : Fintype.card ι = 2) (x y : Point N) :
    SupportedBy (haze x y) (pointSource x y) := by
  intro u hu
  have he (z) : (u z*haze x y z)^2 ≤
      2*((u z*Trails.fall x z)^2 + (u z*Trails.fall y z)^2) := by
    rw [haze,mul_add]
    linarith only [sq_nonneg (u z*Trails.fall x z-u z*Trails.fall y z)]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,hd,nsmul_eq_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => he z) (by positivity)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  push_cast
  linarith only [haze_one hd hu x,haze_one hd hu y,
    point_floor (x:=x) (y:=y) u (Or.inl rfl),point_floor (x:=x) (y:=y) u (Or.inr rfl),
    sq_nonneg ‖weight u (pointSource x y)‖]

theorem error_room (N : ι → ℕ) [∀ i, NeZero (N i)] (hb : broad N) (hw : regular N)
    (a : ι) : 1/(10^14*√(sizeR N)) ≤ signalError (extent N)/2 := by
  have hp := zero_lt_one.trans_le (sizeR_one N)
  have h₁ : 2^extent N ≤ Fintype.card (Point N) := by
    have he : 2^extent N ≤ rad (extent N) :=
      Nat.pow_le_pow_left (by decide : 2 ≤ 1000000000000000000) _
    exact he.trans ((rank_fits hw le_rfl a).trans ((Nat.le_self_pow (by decide : 2 ≠ 0)
      (N a)).trans (hb a)))
  have h₂ : √((2:ℝ)^extent N) ≤ √(sizeR N) :=
    Real.sqrt_le_sqrt (by exact_mod_cast h₁)
  have hs := sqrt_pos.mpr hp
  unfold signalError Boreas.gain
  rw [pow_zero,sqrt_one]
  field_simp
  linarith only [hs,h₂]

end Exciton.Boreas.Vortex
