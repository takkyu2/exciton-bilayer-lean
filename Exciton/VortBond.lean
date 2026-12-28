module

public import Exciton.VortTone

/-! Sum the two-coordinate Gaussian exactly over the signed marks and all integers. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

namespace Arc

variable (q : Arc)

def bond (y : ℝ) (a : q.Tone × ℤ) :=
  q.coeffAt a.1 * gaussian (q.shift a.1 / 8) *
    gaussian (y + q.shift a.1 + a.2 * Solis.period q.scale)

def row (y : ℝ) (c : q.Tone) :=
  q.coeffAt c * gaussian (q.shift c / 8) *
    kernel (Solis.period q.scale) (y + q.shift c)

theorem bond_pos (y : ℝ) (a : q.Tone × ℤ) : 0 < q.bond y a :=
  mul_pos (mul_pos (q.pos _) (exp_pos _)) (exp_pos _)

theorem has_row (y : ℝ) (c : q.Tone) : HasSum (fun j => q.bond y (c,j)) (q.row y c) :=
  (has_kernel q.data.fine.period_two _).mul_left _

theorem two_terms (y : ℝ) (m : ↥(core q.size)) :
    q.row y (some (m,true)) + q.row y (some (m,false)) =
      coeff q.scale q.step q.size m.val / 2 *
        pair (Solis.period q.scale) y (offset q.scale q.step m.val) := by
  simp only [row,coeffAt,shift,ite_true,Bool.false_eq_true,ite_false,neg_div,gaussian_even,
    ← mul_add,pair,sub_eq_add_neg]
  rw [gaussian,← exp_add,neg_div,← sub_eq_add_neg, pay _ _ m.property]

theorem total (y : ℝ) : ∑ c, q.row y c = train q.scale q.step q.size y := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,q.data.mesh.real_shifts]
  congr 1
  · simp [row,coeffAt,shift,gaussian]
  simp only [Fintype.sum_bool,q.two_terms]
  exact sum_attach (core q.size) (fun m => coeff q.scale q.step q.size m / 2 *
    pair (Solis.period q.scale) y (offset q.scale q.step m))

theorem has_bond (y : ℝ) : HasSum (q.bond y) (train q.scale q.step q.size y) := by
  have hs : Summable (q.bond y) :=
    (summable_prod_of_nonneg (fun a => (q.bond_pos y a).le)).mpr
      ⟨fun c => (q.has_row y c).summable,(hasSum_fintype _).summable⟩
  have he : ∑' a, q.bond y a = train q.scale q.step q.size y := by
    rw [hs.tsum_prod,tsum_fintype,← q.total]
    exact sum_congr rfl fun c _ => (q.has_row y c).tsum_eq
  rw [← he]
  exact hs.hasSum

end Arc

end Exciton.Boreas.Vortex
