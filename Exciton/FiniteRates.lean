module

public import Exciton.FerryUniform

/-! All local port and contact coefficients for a fixed library belong to finite sets independent of the number of repetitions. -/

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
variable {κ Y : Type} [Fintype κ] (K : κ → Island Y U) {n p m : ℕ} {x w u : ℝ}

namespace Island
variable (I : Island Y U)
def openBand := I.leftᶜ.card < I.left.card

def lowerSpin : Magnet.Band I.left := ⟨I.leftᶜ.card,mem_Icc.mpr ⟨le_rfl,I.major⟩⟩

def nextSpin : Magnet.Band I.left :=
  ⟨min (I.leftᶜ.card+1) I.left.card,mem_Icc.mpr ⟨le_min (Nat.le_succ _) I.major,min_le_right ..⟩⟩

theorem raised (h : I.openBand) : I.nextSpin.val = I.lowerSpin.val+1 :=
  min_eq_left h

def responseAt (x : I.X) :=
  portEntry I.positive x I.nextSpin I.lowerSpin

def jumpAt (J : Island Y U) (C : Matrix I.X J.X ℂ) (δ : ℝ) :=
  -(law I.positive J.positive I.left J.left C δ)
    (I.lowerSpin,J.nextSpin) (I.nextSpin,J.lowerSpin)

end Island

def leastNonzero {I : Type} [Fintype I] (v : I → ℝ) :=
  ((univ.image v).filter (0 < ·) ∪ {1} : Finset ℝ).min'
    ⟨1,mem_union_right _ (mem_singleton_self _)⟩

theorem least_pos {I : Type} [Fintype I] (v : I → ℝ) : 0 < leastNonzero v := by
  have hm : leastNonzero v ∈ ((univ.image v).filter (0 < ·) ∪ {1} : Finset ℝ) := min'_mem _ _
  rcases mem_union.mp hm with hl|hr
  · exact (mem_filter.mp hl).2
  rw [mem_singleton.mp hr]; exact one_pos

theorem least_le {I : Type} [Fintype I] {v : I → ℝ} (i : I) (h : 0 < v i) :
    leastNonzero v ≤ v i :=
  min'_le _ _ (mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem v (mem_univ i),h⟩))

def portRate :=
  leastNonzero fun i : (Σ a, (K a).X) => ((K i.1).responseAt i.2).re

abbrev Samples (d : ℕ) := Σ a, Σ c, ((K a).X → (K c).X → Fin (d+1)) × Bool

def sample (d : ℕ) (i : Samples K d) :=
  ((K i.1).jumpAt (K i.2.1)
    (Matrix.of fun x y => ((i.2.2.1 x y).val:ℂ)) (if i.2.2.2 then 1 else -1)).re

def jumpRate (d : ℕ) := leastNonzero (sample K d)

theorem portRate_pos : 0 < portRate K := least_pos _

theorem jumpRate_pos (d : ℕ) : 0 < jumpRate K d := least_pos _

end Embed

end Exciton
