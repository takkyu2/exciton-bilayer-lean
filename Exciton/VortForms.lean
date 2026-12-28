module

public import Exciton.VortRect
public import Exciton.EchoBilinear
public import Exciton.TrailGeo

/-! Lift divided mixed coordinate bounds through a local linear reading and weighted row and column estimates. -/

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

omit [DecidableEq I] in
theorem field_form (h : Bath.RowCol L α) (ha : 0 ≤ α)
    (hT : ∀ p, ∑ i, (T p i)^2 ≤ β * ‖p‖^2)
    (hW : ∀ (w : Point N → ℝ) p i, T (weight w p) i = w (a i)*T p i)
    (hw : testing w) (hk : ∀ i j, K i j * w (a j) ≤ L i j * w (a i)) (p q : Wind N) :
    ∑ i, ∑ j, K i j * |T p i| * |T q j| ≤ (β*α) * chargeNorm w p q := by
  have hf := Knots.weighted_bound (A:=T (weight w p)) (B:=T (weight w⁻¹ q)) h.nn h.row h.col
  refine le_trans ?_ (hf.trans ?_)
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hi := hw.1 (a i)
    have hj := hw.1 (a j)
    rw [hW,hW,Pi.inv_apply,abs_mul,abs_mul,abs_of_pos hi,abs_of_pos (inv_pos.mpr hj)]
    calc
      _ = K i j * (|T p i| * |T q j|) := mul_assoc _ _ _
      _ ≤ (L i j * w (a i) * (w (a j))⁻¹) * (|T p i| * |T q j|) := by
        gcongr
        rw [← div_eq_mul_inv,le_div_iff₀ hj]
        exact hk i j
      _ = _ := by ring
  have h₁ := mul_le_mul_of_nonneg_left (hT (weight w p)) (show 0 ≤ α/2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hT (weight w⁻¹ q)) (show 0 ≤ α/2 by positivity)
  unfold chargeNorm
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem field_rectangles (hb : Knots.FlatBound F K) (h : Bath.RowCol L α) (ha : 0 ≤ α)
    (hT : ∀ p, ∑ i, (T p i)^2 ≤ β * ‖p‖^2)
    (hW : ∀ (w : Point N → ℝ) p i, T (weight w p) i = w (a i)*T p i)
    (hk : ∀ w, testing w → ∀ i j, K i j * w (a j) ≤ L i j * w (a i)) :
    Rectangles (fun p => F (T p)) (β*α) := by
  intro w hw x p q s t
  have he := hb.bilinear (T x) (s • T p) (t • T q)
  rw [Knots.diff_swap] at he
  simp only [Knots.diff,Pi.smul_apply,smul_eq_mul,abs_mul] at he
  simp only [corner,map_add,map_smul]
  refine he.trans ?_
  have hu := field_form h ha hT hW hw (hk w hw) p q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (abs_nonneg s))
    (abs_nonneg t))
  simp only [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

end Exciton.Boreas.Vortex
