module

public import Exciton.VortTile
public import Exciton.VortFiber

/-! Integrate the nonnegative edge expansion on the pinned angle cube. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze
variable {C : Type} [Fintype C] {D R Λ : ℝ} {A : ι → ℝ}

variable (d : Ink ι C D R) {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open MeasureTheory Filter Topology
variable {F : Pinned N ℝ → ℝ}

def Ink.edgeTest (A : ι → ℝ) (Λ : ℝ) (φ : Wind N → ℝ) (p : Wind N)
    (u : Lines N × Coloring N C) (t : Pinned N ℝ) :=
  d.factor u.2 * shell φ (lift A Λ (castLines u.1) (fun x => d.write (u.2 x)) + p +
    pinnedMap N A Λ t)

def Ink.cellTerm (A : ι → ℝ) (Λ : ℝ) (φ : Wind N → ℝ) (p : Wind N)
    (u : Lines N × Coloring N C) :=
  ∫ t in cube (Free N), d.edgeTest A Λ φ p u t

def Ink.edgeSum (A : ι → ℝ) (Λ : ℝ) (φ : Wind N → ℝ) (p : Wind N)
    (F : Pinned N ℝ → ℝ) :=
  Continuous F ∧ ∀ t, HasSum (fun u => d.edgeTest A Λ φ p u t) (F t)

theorem Ink.edge_nn (u : Lines N × Coloring N C) (t : Pinned N ℝ) :
    0 ≤ d.edgeTest A Λ φ p u t :=
  (mul_pos (prod_pos (fun _ _ => d.pos _)) (shell_pos _ _)).le

theorem pinned_continuous (hφ : Continuous φ) (w : Wind N) :
    Continuous (fun t => shell φ (w+pinnedMap N A Λ t)) := by
  have hp : Continuous (fun t => w + pinnedMap N A Λ t) :=
    continuous_const.add (pinnedMap N A Λ).continuous_of_finiteDimensional
  exact (((hp.norm.pow 2).neg.div_const 2).sub (hφ.comp hp)).rexp

theorem Ink.cells (hφ : Continuous φ) (hs : d.edgeSum A Λ φ p F) :
    HasSum (d.cellTerm A Λ φ p) (∫ t in cube (Free N), F t) := by
  refine hasSum_integral_of_dominated_convergence (F:=d.edgeTest A Λ φ p)
    (d.edgeTest A Λ φ p)
    (fun u => (continuous_const.mul (pinned_continuous hφ _)).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => (hs.2 t).summable)
    ((cube_int hs.1).congr (Eventually.of_forall fun t => (hs.2 t).tsum_eq.symm))
    (Eventually.of_forall hs.2)
  exact le_of_eq (Real.norm_of_nonneg (d.edge_nn _ _))

end Exciton.Boreas.Vortex
