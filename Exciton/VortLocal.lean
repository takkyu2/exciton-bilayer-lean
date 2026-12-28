module

public import Exciton.VortFeeJet
public import Exciton.VortDecay

/-! A uniform rectangle bound for local functions with exponentially decaying mixed increments. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze Filter Topology
variable {φ ψ : Wind N → ℝ} {α β γ : ℝ} {w : Point N → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {F : (I → ℝ) → ℝ} {K L : I → I → ℝ}
    {a : I → Point N} {T : Wind N →ₗ[ℝ] (I → ℝ)}

def rowBill (ι I : Type) [Fintype ι] [Fintype I] (α : ℝ) :=
  α * exp 20 * Fintype.card I * 15 ^ Fintype.card ι

def rawMatrix (N : ι → ℕ) (I : Type) (α : ℝ) (i j : Point N × I) :=
  α * Trails.fall i.1 j.1

def paidMatrix (N : ι → ℕ) (I : Type) (α : ℝ) (i j : Point N × I) :=
  α * exp 20 * (7/8:ℝ)^distance i.1 j.1

omit [DecidableEq I] in
theorem paid_schur (ha : 0 ≤ α) :
    Bath.RowCol (paidMatrix N I α) (rowBill ι I α) := by
  have h (i : Point N × I) : ∑ j, paidMatrix N I α i j ≤ rowBill ι I α := by
    rw [Fintype.sum_prod_type]
    simp only [paidMatrix,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← mul_sum]
    rw [mul_comm (Fintype.card I:ℝ),rowBill,mul_right_comm α (exp 20)]
    exact mul_le_mul_of_nonneg_left (test_geometric i.1) (by positivity)
  refine ⟨fun i j => by unfold paidMatrix; positivity,h,fun j => ?_⟩
  refine le_trans (sum_le_sum fun i _ => ?_) (h j)
  rw [paidMatrix,paidMatrix,rev]

omit [DecidableEq I] [Fintype I] [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem pay_matrix (ha : 0 ≤ α) (w : Point N → ℝ) (hw : testing w)
    (i j : Point N × I) :
    rawMatrix N I α i j * w j.1 ≤ paidMatrix N I α i j * w i.1 := by
  simpa only [rawMatrix,paidMatrix,mul_assoc] using mul_le_mul_of_nonneg_left
    (hw.pay i.1 j.1) ha

variable {G : (Point N × I → ℝ) → ℝ} {U : Wind N →ₗ[ℝ] (Point N × I → ℝ)}

theorem local_rectangles (hb : Knots.FlatBound G (rawMatrix N I α)) (ha : 0 ≤ α)
    (hU : ∀ p, ∑ i, (U p i)^2 ≤ β * ‖p‖^2)
    (hW : ∀ (w : Point N → ℝ) p i, U (weight w p) i = w i.1 * U p i) :
    Rectangles (fun p => G (U p)) (β*rowBill ι I α) :=
  field_rectangles (a:=Prod.fst) hb (paid_schur ha) (by unfold rowBill; positivity)
    hU hW (pay_matrix ha)

theorem lifted_rectangles {Q : ι → Arc} {W : (Edge N → ℝ) → ℝ}
    (hb : Knots.FlatBound W (rawMatrix N ι α)) (ha : 0 ≤ α)
    (hβ : 0 ≤ β) (hh : ∀ i, 8/(Q i).depth ≤ β) :
    Rectangles (liftedFee Q (fun y => W (Function.uncurry y))) (65*β+65*rowBill ι ι α) :=
  (fee_rectangles hβ hh).add (local_rectangles hb ha physical_sq physical_weight)

end Exciton.Boreas.Vortex
