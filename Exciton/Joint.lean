module

public import Exciton.Lifted
public import Exciton.Slot

/-! Comparison with every pair of physical layer counts, with no neutrality constraint on the comparison state. -/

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

def joint (n r : ℕ) (i : Fixed X n × Fixed X r) : Fock X :=
  (i.1.val,i.2.val)

def jointH (g : Net X E) (n r : ℕ) (U : ℝ) :=
  (full g U 0 0).submatrix (joint n r) (joint n r)

theorem joint_hermitian (g : Net X E) (n r : ℕ) (U : ℝ) : (jointH g n r U).IsHermitian :=
  (full_hermitian ..).submatrix _

def jointEnergy (g : Net X E) (n r : ℕ) (U : ℝ) :=
  bottom (joint_hermitian g n r U)

theorem joint_canonical (g : Net X E) (m : ℕ) (U : ℝ) :
    jointEnergy g m m U = groundEnergy g m U 0 0 := rfl

theorem joint_bias (m n r : ℕ) (a b C : ℝ) (g : Net X E) (U : ℝ) :
    (lifted g U m a b - C • 1).submatrix (joint n r) (joint n r) =
      jointH g n r U - (C + tiltCost m n r a b) • 1 := by
  ext ⟨s,t⟩ ⟨v,w⟩
  by_cases hs : s = v <;> by_cases ht : t = w <;>
    simp [lifted,layerBias,jointH,joint,Subtype.val_inj,
      hs,ht,v.property,w.property,Complex.real_smul]
  ring

theorem lower_of_shift {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Mat I} (h : A.IsHermitian) {C : ℝ} (hp : (A - C • 1).PosSemidef) : C ≤ bottom h := by
  obtain ⟨w,hw,he⟩ := Magnet.choose_ground h
  have ht := (hp.dotProduct_mulVec_nonneg w).1
  rw [sub_mulVec,smul_mulVec,one_mulVec,he,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,Complex.sub_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,
    smul_eq_mul,Complex.zero_re,sub_nonneg] at ht
  exact le_of_mul_le_mul_right ht (Magnet.weight_pos hw)

theorem joint_le {a b C : ℝ}
    (h : (lifted g U m a b - C • 1).PosSemidef)
    (hn : n ≤ Fintype.card X) (hr : r ≤ Fintype.card X) :
    C + tiltCost m n r a b ≤ jointEnergy g n r U := by
  let _ := fixed_nonempty hn
  let _ := fixed_nonempty hr
  exact lower_of_shift _ (by rw [← joint_bias]; exact h.submatrix _)
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h : ℝ}

def penalty (m n r : ℕ) (μ : ℝ) :=
  μ * (((n:ℝ)-m)+(r-m)) + 98/100 * (|((n:ℝ)-m)| + |(r:ℝ)-m|)

def favor (m n : ℕ) : ℝ := if m ≤ n then 98/100 else -(98/100)

theorem favor_abs (m n : ℕ) : |favor m n| ≤ 98/100 := by unfold favor; split <;> norm_num

theorem favor_mul (m n : ℕ) : favor m n * ((n:ℝ)-m) = 98/100 * |(n:ℝ)-m| := by
  unfold favor
  split
  · next h => rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · next h => rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (not_le.mp h).le)),neg_mul,mul_neg]

theorem tilt_penalty (m n r : ℕ) (μ : ℝ) :
    tiltCost m n r (μ+favor m n) (μ+favor m r) = penalty m n r μ := by
  rw [tiltCost,add_mul,add_mul,favor_mul,favor_mul,penalty]; ring

theorem array_penalty (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    (hn' : n ≤ Fintype.card (Box (period a q) N))
    (hr' : r ≤ Fintype.card (Box (period a q) N)) :
    groundEnergy (array a p q N h) (filling p N) U 0 0 +
      penalty (filling p N) n r (edgeField p q) ≤ jointEnergy (array a p q N h) n r U := by
  let u : Tilt := fun b => favor (filling p N) (if b then r else n)
  have hp := array_psd a hpq ha hn hi hh hu (u := u) (fun _ => favor_abs _ _)
  rw [← tilt_penalty]
  exact joint_le hp hn' hr'

end Exciton.Cold
