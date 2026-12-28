module

public import Exciton.SingleCharge

/-! Simultaneous transfer and charge costs from two independent stability regions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology Orbital Weak Torus Torus.Plateau
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    {g : Net X E} {d : Pairing X} {u : Tilt} {K : Op (Mode X)}
    {β U : ℝ} {m n r : ℕ} {W : Matrix (Fock X) (Space X) ℂ}

variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h : ℝ}
 {μ : ℝ}

theorem slope_range {x y c : ℝ} (hu : U ≤ scale) (hp : 0 < U)
    (h₁ : U/64*x + 3*U/8*|y| ≤ c)
    (h₂ : x + 98/100*|y| - U/2*y ≤ c) :
    U/32*x + U/64*|x| + 3*U/8*|y| ≤ c := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have hm : U ≤ 1 := by unfold scale at hu; linarith
    have hh := mul_le_mul_of_nonneg_left (le_abs_self y) hp.le
    have ha := mul_le_mul_of_nonneg_right hm (abs_nonneg y)
    have hb := mul_le_mul_of_nonneg_right hm hx
    linarith [abs_nonneg y]
  rw [abs_of_neg (not_le.mp hx)]
  linarith only [h₁]

theorem two_slopes (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ U/1000000000000000) (hp : 0 < U) (hu : U ≤ scale)
    (hn' : n ≤ Fintype.card (Box (period a q) N))
    (hr' : r ≤ Fintype.card (Box (period a q) N)) :
    U/32 * (edgeField p q * ((n:ℝ)+r-2*filling p N)) + U/64 * |(n:ℝ)+r-2*filling p N| +
      3*U/8 * |(n:ℝ)-r| ≤ centeredCost (array a p q N h) (filling p N) n r U := by
  have he : |edgeField p q * ((n:ℝ)+r-2*filling p N)| = |(n:ℝ)+r-2*filling p N| := by
    rw [abs_mul,field_unit,one_mul]
  rw [← he]
  apply slope_range hu hp
  · linarith only [centered_lower a hpq ha hn hi hh hp hu hn' hr']
  have h₁ : |h| ≤ scale := by linarith
  have h₂ : |U| ≤ scale := by rwa [abs_of_pos hp]
  have ht := array_penalty a hpq ha hn hi h₁ h₂ hn' hr'
  have hv := abs_sub ((n:ℝ)-filling p N) ((r:ℝ)-filling p N)
  rw [sub_sub_sub_cancel_right] at hv
  rw [penalty] at ht
  rw [centeredCost]
  linarith only [ht,hv]

theorem narrow_plateau (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ U/1000000000000000) (hp : 0 < U) (hu : U ≤ scale)
    (hn' : n ≤ Fintype.card (Box (period a q) N)) :
    groundEnergy (array a p q N h) (filling p N) U 0 0 +
      U/16 * edgeField p q * ((n:ℝ)-filling p N) + U/32 * |(n:ℝ)-filling p N| ≤
      groundEnergy (array a p q N h) n U 0 0 := by
  have he := two_slopes a hpq ha hn hi hh hp hu hn' hn'
  rw [centeredCost,joint_canonical,sub_self,abs_zero,mul_zero,mul_zero,sub_zero,
    show (n:ℝ)+n-2*filling p N = 2*((n:ℝ)-filling p N) by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith only [he]

end Exciton.Cold
