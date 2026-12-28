module

public import Exciton.SideCount

/-! The two-species charge counts the population twice and a single hop once. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

theorem dock_mass (m : ℕ) :
    Through (dock (X:=X) m) (Magnet.mass X) ((m:ℝ) • (1:Mat (Fixed X m))) := by
  rw [← Complex.coe_smul,Complex.ofReal_natCast,← number_sum]
  exact Through.sum univ fun i _ => dock_number ..

theorem dock_counter (m n : ℕ) (u v : ℝ) :
    Through (dockPair m n) (counter X Y u v)
      ((u*m+v*n) • (1 : Mat (Duo X Y m n))) := by
  have he := ((through_tensor (dock_mass (X:=X) m)
    (Through.one (V:=dock (X:=Y) n))).real u).add ((through_tensor .one (dock_mass _)).real v)
  rw [counter_eq,dockPair]
  simpa only [smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul,add_smul] using he

def balance (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (u v : ℝ) :=
  liftField (counter X Y u v)

theorem balance_hermitian (u v : ℝ) : (balance X Y u v).IsHermitian := by
  rw [balance,IsHermitian,lift_adj,counter,(count_hermitian ..).eq]

theorem balance_green (g : Net X E) (f : Net Y R) (U u v : ℝ) :
    bracket (balance X Y u v) (green (unionH_hermitian g f U)) = 0 := by
  apply sub_eq_zero.mpr
  suffices he : Commute (balance X Y u v) (unionH g f U) from
    (diagFun_commutes _ _ he.symm).symm.eq
  change Commute _ (liftField (combined g f U) - U • _)
  apply Commute.sub_right
  · apply sub_eq_zero.mp
    change bracket (liftField (counter X Y u v)) _ = 0
    rw [lift_bracket,show bracket (counter X Y u v) (combined g f U) = 0 from
      sub_eq_zero.mpr (counter_combined g f U u v).eq]
    simp [liftField]
  symm
  exact (commSum fun i => (commute_lift (counter_probes u v i)).symm).smul_left _

theorem balance_population (u v : ℝ) (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :
    balance X Y u v *ᵥ population M P =
      ((2*(u*m+v*n):ℝ):ℂ) • population M P := by
  have he := dock_counter (X:=X) (Y:=Y) m n u v
  rw [population,mulVec_mulVec,balance,liftField,Matrix.add_mul,channel_mul,channel_mul,
    Matrix.one_mul,he,Matrix.mul_smul,Matrix.mul_one,← Complex.coe_smul,
    channel_left,channel_right,Complex.conj_ofReal,← add_smul,smul_mulVec,two_mul,← Complex.ofReal_add]

theorem balance_hop (u v : ℝ) (C : Matrix X Y ℂ) :
    bracket (balance X Y u v) (liftField (bridge C)) = (u-v) • liftField (bridge C) := by
  rw [balance,lift_bracket,counter_hop,lift_real]


end Virtual

end Exciton
