module

public import Exciton.OutsidePopulation

/-! Moving a joint field onto the remaining particle coordinates. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

def fieldOut (s : Finset T) (f : ℝ → ℝ → ℝ) :=
  levels fun v => f (D.remaining s false v) (D.remaining s true v)

theorem remote_field (ha : a ∈ s) (J : Mat (Fock (D.piece a).X)) (f : ℝ → ℝ → ℝ) :
    Commute (ship (D.piece a).injective J) (D.fieldOut s f) := by
  let W := ship (D.piece a).injective J
  have hc (b : Bool) : Commute W (levels (D.remaining s b)) := by
    rw [D.remaining_matrix]
    exact Commute.sum_right _ _ _ fun c h =>
      D.remote_size (a:=a) (c:=c) (fun h' => (mem_sdiff.mp h).2 (h' ▸ ha)) J b
  show W * _ = _ * W
  ext i j
  rw [fieldOut,levels,mul_diagonal,diagonal_mul,mul_comm]
  by_cases he : W i j = 0
  · simp [he]
  have ht (b : Bool) : D.remaining s b j = D.remaining s b i := by
    have hh := congrArg (fun M => M i j) (hc b).eq
    rw [levels,mul_diagonal,diagonal_mul,mul_comm] at hh
    exact Complex.ofReal_injective (mul_right_cancel₀ he hh)
  rw [ht,ht true]

def fieldCost (K : ℕ) (ν : ℝ) (s : Finset T) := 2*K*ν*s.card

omit [Fintype T] [DecidableEq T] [Fintype Z] in
theorem move_field (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν) (s : Finset T) :
    source Z f ≤ D.fieldOut s f + fieldCost K ν s • (1:Mat (Fock Z)) ∧
    D.fieldOut s f ≤ source Z f + fieldCost K ν s • (1:Mat (Fock Z)) := by
  have h (i : Fock Z) :
      |f i.1.card i.2.card - f (D.remaining s false i) (D.remaining s true i)| ≤
        fieldCost K ν s := by
    refine (hf ..).trans ((mul_le_mul_of_nonneg_left (add_le_add
      (D.remaining_bound hK s false i) (D.remaining_bound hK s true i)) hν).trans ?_)
    unfold fieldCost
    exact le_of_eq (by ring)
  constructor <;>
    rw [Matrix.le_iff,Thermal.source,fieldOut,levels,levels,← Complex.coe_smul,smul_one_eq_diagonal,
      diagonal_add,diagonal_sub] <;>
    refine posSemidef_diagonal_iff.mpr fun i => ?_ <;>
    simp only [← Complex.ofReal_add,← Complex.ofReal_sub] <;>
    norm_cast <;> linarith only [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2]

end Layout

end Embed

end Exciton
