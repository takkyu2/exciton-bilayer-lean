module

public import Exciton.PhysicalPressure

/-! A single strictly positive spectral threshold for every packing drawn from a finite list. -/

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
variable {κ Y : Type} [Fintype κ] (K : κ → Island Y U)

def thresholdOf := (univ.image (fun k => (K k).gap) ∪ {1} : Finset ℝ).min'
  (by exact ⟨1,mem_union_right _ (mem_singleton_self _)⟩)

theorem threshold_pos : 0 < thresholdOf K := by
  have hh : thresholdOf K ∈ (univ.image (fun k => (K k).gap) ∪ {1} : Finset ℝ) :=
    min'_mem _ _
  rcases mem_union.mp hh with ha|hb
  · obtain ⟨k,_,he⟩ := mem_image.mp ha
    exact he ▸ (K k).gap_pos
  rw [mem_singleton.mp hb]
  exact zero_lt_one

theorem threshold_le (k : κ) : thresholdOf K ≤ (K k).gap :=
  min'_le _ _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))

abbrev Tiles (τ : T → κ) := Σ a, (K (τ a)).X

def repeatAt (τ : T → κ) (e : Tiles K τ ≃ Z) : Layout T Z U where
  piece a :=
    { (K (τ a)) with
      p := fun x => e ⟨a,x⟩
      injective := by
        intro x y he
        simpa using e.injective he }
  label z := (e.symm z).1
  range a z := by
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective z
    rw [e.symm_apply_apply]
    constructor
    · rintro ⟨u,hu⟩
      exact congrArg Sigma.fst (e.injective hu).symm
    intro he
    change i = a at he
    subst i
    exact ⟨x,rfl⟩

omit [Fintype Z] [Fintype T] [DecidableEq T] [DecidableEq Z] in
theorem repeat_uniform (τ : T → κ) (e : Tiles K τ ≃ Z) :
    (repeatAt K τ e).uniform (thresholdOf K) :=
  ⟨threshold_pos K,fun a => threshold_le K (τ a)⟩


end Embed

end Exciton
