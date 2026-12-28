module

public import Exciton.VortForms

/-! The physical reading of the two Gaussian coordinates commutes with every spatial weight. -/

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

def physicalMap (N : ι → ℕ) : Wind N →ₗ[ℝ] (Edge N → ℝ) where
  toFun p e := physical p e.1 e.2
  map_add' p q := by
    funext e
    simp only [Pi.add_apply,physical,first,other,mainCol,col_add]; ring
  map_smul' c p := by
    funext e
    simp only [Pi.smul_apply,physical,first,other,mainCol,col_smul,RingHom.id_apply,smul_eq_mul]
    ring

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem physical_weight (w : Point N → ℝ) (p : Wind N) (e : Edge N) :
    physicalMap N (weight w p) e = w e.1 * physicalMap N p e := by
  simp only [physicalMap,LinearMap.coe_mk,AddHom.coe_mk,physical,first,other,mainCol,col_weight]
  ring

theorem physical_sq (p : Wind N) :
    ∑ e, (physicalMap N p e)^2 ≤ 65*‖p‖^2 := by
  rw [Fintype.sum_prod_type,wind_norm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right
    (le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))) _) (by norm_num))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  change (first p x i - 8*other p x i)^2 ≤ 65*((first p x i)^2 + (other p x i)^2)
  linarith only [sq_nonneg (8*first p x i+other p x i)]

variable {G : (Edge N → ℝ) → ℝ} {J P : Edge N → Edge N → ℝ}

theorem physical_rectangles (hb : Knots.FlatBound G J) (h : Bath.RowCol P α) (ha : 0 ≤ α)
    (hk : ∀ w, testing w → ∀ i j, J i j * w j.1 ≤ P i j * w i.1) :
    Rectangles (fun p => G (physicalMap N p)) (65*α) :=
  field_rectangles (a:=Prod.fst) hb h ha physical_sq physical_weight hk

end Exciton.Boreas.Vortex
