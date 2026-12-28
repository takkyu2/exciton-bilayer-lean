module

public import Exciton.ThawLeading

/-! Put the original spin cost back, with the phase per lattice step and the physical cell lengths. -/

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

def spinLog (P : ι → ℕ) (K ρ : ι → ℝ) (θ : Point N → ℝ) (μ : ℝ) :=
  -spinCost P K (μ • ρ) θ

theorem CoolingData.spin_step (D : CoolingData K) (ht : torque N P K ρ = (1/4:ℝ)^2)
    (hr : 0 < ξ) (hs : ξ * (Fintype.card (Point N) * ∑ i, K i) ≤ 1/10^5)
    (θ : Point N → ℝ) : ∃ L C, QuadraticAt (spinLog P K ρ θ) L C ξ := by
  let k (e : Edge N) := K e.2
  let u (e : Edge N) := kick P ρ e.2
  have hh : ∑ e, k e*(u e)^2 = (1/4:ℝ)^2 := by
    rw [Fintype.sum_prod_type]
    simpa only [k,u,kick,sum_const,card_univ,nsmul_eq_mul,torque] using ht
  have hm : ξ * ∑ e, k e ≤ 1/10^5 := by
    rw [Fintype.sum_prod_type]
    simpa only [k,sum_const,card_univ,nsmul_eq_mul] using hs
  have he : spinLog P K ρ θ = leading k (Trails.slope θ) u := by
    funext μ
    rw [spinLog,leading,Fintype.sum_prod_type]
    simp only [k,u,kick,Trails.slope,spinCost,Pi.smul_apply,smul_eq_mul]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
    rw [show μ*(2*((P i:ℝ)*ρ i)) = 2*(P i*(μ*ρ i)) by ring]
  rw [he]
  exact ⟨_,_,leading_step (K:=k) (U:=u) (fun e => zero_le_one.trans (D.unitK e.2))
    (fun e => D.kick_le ht e.2) hh hr hm _⟩

end Exciton.Boreas.Vortex
