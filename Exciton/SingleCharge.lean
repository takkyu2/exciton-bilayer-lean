module

public import Exciton.PhysicalTilt

/-! Individual addition and removal energies in either layer, allowing the other layer to remain fixed. -/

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

def centeredCost (g : Net X E) (m n r : ℕ) (U : ℝ) := jointEnergy g n r U -
  groundEnergy g m U 0 0 - U/2*((n:ℝ)-r)

theorem centered_lower (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ U/1000000000000000) (hp : 0 < U) (hu : U ≤ scale)
    (hn' : n ≤ Fintype.card (Box (period a q) N))
    (hr' : r ≤ Fintype.card (Box (period a q) N)) :
    edgeField p q * (U/64) * ((n:ℝ)+r-2*filling p N) + 3*U/8 * |(n:ℝ)-r| ≤
      centeredCost (array a p q N h) (filling p N) n r U := by
  let D := (n:ℝ)-r
  let μ : ℝ := if 0 ≤ D then 3*U/8 else -(3*U/8)
  have hm : |μ| ≤ 3*U/8 := by
    unfold μ; split <;> simp [abs_of_pos (by positivity : 0 < 3*U/8)]
  have he : μ * D = 3*U/8 * |D| := by
    unfold μ
    split
    · next h => rw [abs_of_nonneg h]
    next h => rw [abs_of_neg (not_le.mp h),neg_mul,mul_neg]
  have ht := joint_le (swing_psd a hpq ha hn hi hh hp hu hm) hn' hr'
  rw [tiltCost] at ht
  rw [centeredCost]
  unfold D at he
  linarith only [ht,he]

theorem field_unit (p q : ℕ) : |edgeField p q| = 1 := by
  unfold edgeField; split <;> simp

def OneParticle (m n r : ℕ) :=
  (n = m ∧ (r = m+1 ∨ m = r+1)) ∨ (r = m ∧ (n = m+1 ∨ m = n+1))

theorem one_cost (hw : OneParticle m n r) :
    |(n:ℝ)-r| = 1 ∧ |(n:ℝ)+r-2*m| = 1 := by
  rcases hw with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    push_cast <;> constructor <;> rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] <;>
    first | left; ring1 | right; ring1

theorem one_particle (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ U/1000000000000000) (hp : 0 < U) (hu : U ≤ scale)
    (hn' : n ≤ Fintype.card (Box (period a q) N))
    (hr' : r ≤ Fintype.card (Box (period a q) N)) (hw : OneParticle (filling p N) n r) :
    23*U/64 ≤ centeredCost (array a p q N h) (filling p N) n r U := by
  apply le_trans _ (centered_lower a hpq ha hn hi hh hp hu hn' hr')
  have hb := neg_abs_le (edgeField p q * (U/64) * ((n:ℝ)+r-2*filling p N))
  rw [abs_mul,abs_mul,field_unit,(one_cost hw).2,abs_of_pos (by positivity : 0 < U/64)] at hb
  rw [(one_cost hw).1]
  linarith

theorem charge_gap (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ U/1000000000000000) (hp : 0 < U) (hu : U ≤ scale)
    (hn' : n ≤ Fintype.card (Box (period a q) N))
    (hr' : r ≤ Fintype.card (Box (period a q) N))
    {k l : ℕ} (hk : k ≤ Fintype.card (Box (period a q) N))
    (hl : l ≤ Fintype.card (Box (period a q) N))
    (hw : OneParticle (filling p N) n r) (hv : OneParticle (filling p N) k l)
    (hQ : r+1 = n) (hQ' : k+1 = l) :
    23*U/32 ≤ jointEnergy (array a p q N h) n r U + jointEnergy (array a p q N h) k l U -
      2 * groundEnergy (array a p q N h) (filling p N) U 0 0 := by
  have h₁ := one_particle a hpq ha hn hi hh hp hu hn' hr' hw
  have h₂ := one_particle a hpq ha hn hi hh hp hu hk hl hv
  subst n l
  simp only [centeredCost,Nat.cast_add,Nat.cast_one] at h₁ h₂
  linarith

end Exciton.Cold
