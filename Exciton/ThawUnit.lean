module

public import Exciton.ShelfTotal
public import Exciton.LedgeApply
public import Exciton.TrailRows

/-! Elementary scales for one twist normalized by its spin energy. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Torus.Trails Knots Glide
variable {P : ι → ℕ} {ρ K : ι → ℝ} {ξ μ γ : ℝ} {θ : Point N → ℝ}
    {A : Edge N → ℝ} {W : (Edge N → ℝ) → ℝ}

def kick (P : ι → ℕ) (ρ : ι → ℝ) (i : ι) := 2*((P i:ℝ)*ρ i)

def pushBond (P : ι → ℕ) (ρ : ι → ℝ) (ξ : ℝ) (e : Edge N) :=
  -(ξ*kick P ρ e.2)

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem angle_push (P : ι → ℕ) (ρ : ι → ℝ) (θ : Point N → ℝ) (ξ μ : ℝ) :
    angleBond P ((μ+ξ) • ρ) θ = angleBond P (μ • ρ) θ + pushBond P ρ ξ ∧
    angleBond P ((μ-ξ) • ρ) θ = angleBond P (μ • ρ) θ - pushBond P ρ ξ := by
  constructor <;> funext e <;>
    simp only [angleBond,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,pushBond,kick] <;> ring

omit [DecidableEq ι] in
theorem CoolingData.floorK (D : CoolingData K) (i : ι) : 10^40 ≤ K i := by
  have hs : 10^20 ≤ (D.arcs i).scale := by
    rw [Arc.power]
    exact (show (10:ℝ)^20 ≤ (10^21)^8 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (D.room i) 8)
  rw [← Arc.scale_sq (D.root i)]
  exact (show (10:ℝ)^40 ≤ (10^20)^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hs 2)

omit [DecidableEq ι] in
theorem CoolingData.unitK (D : CoolingData K) (i : ι) : 1 ≤ K i := by
  linarith [D.floorK i]

theorem CoolingData.kick_le (D : CoolingData K)
    (ht : torque N P K ρ = (1/4:ℝ)^2) (i : ι) : |kick P ρ i| ≤ 1/10^12 := by
  have hm : 1 ≤ (Fintype.card (Point N):ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos (α:=Point N))
  have hn (j : ι) (_ : j ∈ univ) : 0 ≤ K j*(kick P ρ j)^2 :=
    mul_nonneg (by linarith [D.unitK j]) (sq_nonneg _)
  have he : K i*(kick P ρ i)^2 ≤ (1/4:ℝ)^2 :=
    (single_le_sum hn (mem_univ i)).trans ((le_mul_of_one_le_left (sum_nonneg hn) hm).trans_eq ht)
  nlinarith [sq_abs (kick P ρ i),abs_nonneg (kick P ρ i),
    mul_le_mul_of_nonneg_right (D.floorK i) (sq_nonneg (kick P ρ i))]

theorem CoolingData.push_le (D : CoolingData K)
    (ht : torque N P K ρ = (1/4:ℝ)^2) (ξ : ℝ) :
    ∑ e : Edge N, (pushBond P ρ ξ e)^2 ≤ ξ^2 := by
  have he : (∑ i, (kick P ρ i)^2) ≤ ∑ i, K i*(kick P ρ i)^2 :=
    sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _) (D.unitK i)
  rw [Fintype.sum_prod_type]
  simp only [pushBond,neg_sq,mul_pow,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card (Point N)))).trans
    (ht.le.trans (by norm_num))

end Exciton.Boreas.Vortex
