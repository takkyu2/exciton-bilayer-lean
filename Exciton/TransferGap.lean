module

public import Exciton.Joint

/-! Layer-transfer plateau and neutral charge-pair inequalities at fixed imbalance. -/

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

theorem transfer_plateau (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    (hn' : n ≤ Fintype.card (Box (period a q) N)) :
    groundEnergy (array a p q N h) (filling p N) U 0 0 +
      2 * edgeField p q * ((n:ℝ)-filling p N) + 49/25 * |(n:ℝ)-filling p N| ≤
      groundEnergy (array a p q N h) n U 0 0 := by
  have he := array_penalty a hpq ha hn hi hh hu hn' hn'
  rw [joint_canonical,penalty] at he
  linarith

theorem fixed_spin_penalty (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    (hn' : n ≤ Fintype.card (Box (period a q) N))
    (hr' : r ≤ Fintype.card (Box (period a q) N))
    (hv : n+r = 2*filling p N) :
    groundEnergy (array a p q N h) (filling p N) U 0 0 + 98/100 * |(n:ℝ)-r| ≤
      jointEnergy (array a p q N h) n r U := by
  have hv' : (n:ℝ)+r = 2*(filling p N:ℝ) := by exact_mod_cast hv
  have he := array_penalty a hpq ha hn hi hh hu hn' hr'
  rw [penalty,show (n:ℝ)-filling p N+(r-filling p N) = 0 by linarith,mul_zero,zero_add] at he
  refine le_trans ?_ he
  gcongr
  rw [show (n:ℝ)-r = (n-filling p N)-(r-filling p N) by ring]
  exact abs_sub _ _

end Exciton.Cold
