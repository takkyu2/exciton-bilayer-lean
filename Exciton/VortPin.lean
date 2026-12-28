module

public import Exciton.VortProduct
public import Exciton.VortCoordinates
public import Exciton.VortHaar

/-! Use one unit-period angle per noncentral point as the common gradient coordinates. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology
variable {A : ι → ℝ} {Λ α : ℝ} {φ : Wind N → ℝ} {p w : Wind N} {l₀ : List (Wind N)}


abbrev Free (N : ι → ℕ) := {x : Point N // x ≠ 0}

abbrev Pinned (N : ι → ℕ) (M : Type) := Free N → M

variable {M : Type} [AddCommGroup M]

open Classical in
def extend (u : Pinned N M) (x : Point N) : M := if h : x ≠ 0 then u ⟨x,h⟩ else 0

def restrict0 (u : Point N → M) : Pinned N M := fun x => u x - u 0

section
omit [DecidableEq ι] [∀ i, NeZero (N i)]

@[simp] theorem extend_zero (u : Pinned N M) : extend u 0 = 0 := by simp [extend]

@[simp] theorem extend_coe (u : Pinned N M) (x : Free N) : extend u x = u x := by
  simp [extend,x.property]

@[simp] theorem restrict_extend (u : Pinned N M) : restrict0 (extend u) = u := by
  funext x; simp [restrict0]

theorem extend_restrict (u : Point N → M) (x : Point N) :
    extend (restrict0 u) x = u x - u 0 := by
  by_cases hx : x = 0
  · subst x; simp
  simp [extend,hx,restrict0]

theorem extend_add (u v : Pinned N M) : extend (u+v) = extend u + extend v := by
  funext x
  by_cases hx : x = 0
  · subst x; simp
  simp [extend,hx]

theorem extend_smul (u : Pinned N ℝ) (c : ℝ) : extend (c • u) = c • extend u := by
  funext x
  by_cases hx : x = 0
  · subst x; simp
  simp [extend,hx]

end

omit [∀ i, NeZero (N i)] in
theorem delta_extend_restrict (u : Point N → M) :
    delta (extend (restrict0 u)) = delta u := by
  rw [show extend (restrict0 u) = _ from funext (extend_restrict u)]
  exact normalize u

def pinnedMap (N : ι → ℕ) (A : ι → ℝ) (Λ : ℝ) : Pinned N ℝ →ₗ[ℝ] Wind N where
  toFun t := lift A Λ (delta (extend t)) 0
  map_add' t u := by rw [extend_add,delta_add,← lift_add,add_zero]
  map_smul' c t := by
    apply wind_ext
    rintro (i|i|i) x <;> simp [lift,extend_smul,delta,diff]
    ring

omit [∀ i, NeZero (N i)] in
theorem pinnedMap_apply (A : ι → ℝ) (Λ : ℝ) (t : Pinned N ℝ) :
    pinnedMap N A Λ t = lift A Λ (delta (extend t)) 0 := rfl

omit [∀ i, NeZero (N i)] in
theorem pinnedMap_grad (A : ι → ℝ) (Λ : ℝ) (t : Pinned N ℝ) :
    pinnedMap N A Λ t = grad A (Λ • extend t) := by
  apply wind_ext
  rintro (i|i|i) x <;> simp [pinnedMap_apply,lift,grad,delta,diff,fd]
  ring

theorem pinned_inj (ha : Coeff A) (hΛ : 0 < Λ) : Function.Injective (pinnedMap N A Λ) := by
  intro t u h
  have he := congrArg (recover A Λ) h
  rw [pinnedMap_apply,pinnedMap_apply,recover_lift ha hΛ,recover_lift ha hΛ] at he
  have hg := pinned_injective he (by simp)
  simpa using congrArg restrict0 hg

end Exciton.Boreas.Vortex
