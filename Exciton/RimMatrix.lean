module

public import Exciton.RimMiddle
public import Exciton.OrientLaws

/-! Exact mirror, one-tip and two-tip matrices, in the microscopic order of the tree sites. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

open Classical in
def mirror (h : Wide s r) (d : Bool) : Mat (Wood d s r) :=
  Matrix.of fun x y => if ∃ i : Axis d,
    follows (pack (treeAt h false x)) (pack (treeAt h true y)) i then 1 else 0

open Classical in
def links (h : Wide s r) (b u : Bool) (i : Axis d) : Mat (Wood d s r) :=
  Matrix.of fun x y => if border (treeAt h b x) (treeAt h u y) i then 1 else 0

omit [NeZero r] in
theorem mirror_eq (h : Wide s r) (d : Bool) :
    mirror h d = parallel ((motif d).core s r) := by
  ext x y
  have he : (∃ i : Axis d, follows (pack (treeAt h false x)) (pack (treeAt h true y)) i) ↔
      x ∈ (motif d).core s r ∧ x=y := by
    constructor
    · rintro ⟨i,hi⟩
      exact ((mirror_only h i).mp ((open_step i).mpr hi)).2
    intro hc
    exact ⟨yDir d,(open_step _).mp ((mirror_road h x y).mpr hc)⟩
  simp only [mirror,of_apply,parallel,diagonal_apply]
  split_ifs <;> grind

theorem lateral_eq (h : Wide s r) (b : Bool) {i : Axis d} (hi : i.val ≠ .y) :
    links h b b i = Matrix.single (endSite s r (i,true)) (endSite s r (i,false)) 1 := by
  ext x y
  have he := side_pair (x:=x) (y:=y) (b:=b) (u:=b) h hi
  simp only [links,of_apply,Matrix.single_apply]
  split_ifs <;> grind

theorem end_inj : Function.Injective (endSite s r (A:=Arm d)) := by
  intro i j he
  simp [endSite,stem] at he
  exact he

theorem axial_eq (h : Wide s r) (d : Bool) :
    links h true false (yDir d) =
      doubleTip (endSite s r (yDir d,true)) (endSite s r (yDir d,false)) := by
  ext x y
  have he := axial_pair (d:=d) (x:=x) (y:=y) (b:=true) (u:=false) h
  have hn : endSite s r (yDir d,true) ≠ endSite s r (yDir d,false) :=
    fun e => (show true ≠ false by decide) (congrArg Prod.snd (end_inj e))
  simp only [Bool.exists_bool,true_and] at he
  simp only [links,of_apply,doubleTip,Matrix.add_apply,Matrix.single_apply]
  split_ifs <;> grind

end Atlas

end Exciton
