module

public import Exciton.TensorValue

/-! Two-point deficit bound within the top weight and the exchange symmetry of cooled correlations. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

open Filter Topology

theorem ground_swap (g : Net X E) (hm : m ≤ Fintype.card X) (U : ℝ) (x y : X) :
    (groundG g m U x y).re = (groundG g m U y x).re :=
  tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (G_limit g hm U x y))
    (((Complex.continuous_re.tendsto _).comp (G_limit g hm U y x)).congr'
      (Eventually.of_forall fun _ => (G_symmetric g m U _ x y).symm))

theorem cross_re (g : Net X E) (hm : m ≤ Fintype.card X) (U : ℝ) (x y : X) :
    (cross g m U x y).re = 2*(groundG g m U x y).re := by
  rw [cross,Complex.add_re,ground_swap g hm U y x,two_mul]

theorem deficit_pair (m : ℕ) (x y : X) :
    ((1 - polar m x)*(1 - polar m y)).PosSemidef := by
  have ho : (1 : Mat (Sector X m)) = diagonal (fun _ => 1) := by
    ext; simp [Matrix.one_apply,diagonal_apply]
  rw [ho,polar_diag,polar_diag,diagonal_sub,diagonal_sub,diagonal_mul_diagonal]
  apply posSemidef_diagonal_iff.mpr
  intro i
  split_ifs <;> norm_num

theorem vertical_lower (hu : UnitState g U M) (x y : X) :
    (polarization M x).re + (polarization M y).re - 1 ≤ (readAt M (vertical m x y)).re := by
  have h := (Complex.nonneg_iff.mp
    ((deficit_pair m x y).dotProduct_mulVec_nonneg (flat M))).1
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    sub_mulVec,sub_mulVec,sub_mulVec,one_mulVec,dotProduct_sub,dotProduct_sub,
    dotProduct_sub,hu.unit,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.one_re] at h
  unfold polarization readAt vertical
  linarith

theorem top_polar (h : Connected g U) (hs : Alternating g L)
    (hx : x ∈ L) (hsz : Lᶜ.card < L.card) {R : Mat (Fixed X L.card)}
    (hu : UnitState g U R) :
    (polarization R x).re = (port h hsz x).re * ((L.card:ℝ)-Lᶜ.card) := by
  rw [spin_profile h hs hsz hsz.le le_rfl hu,show color L x = 1 by simp [color,hx],
    one_mul,← card_add_card_compl L,Nat.cast_add]
  simp [Complex.mul_re]
  ring_nf
  exact Or.inl trivial

end Magnet

end Exciton
