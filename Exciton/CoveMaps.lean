module

public import Exciton.CoveZone

/-! Admissibility of the entire near displacement in the remaining system. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

variable {e d : ℕ} {τ : ℝ} {P : Wind N → ℂ}

variable {d₀ : I → ℕ} {f₀ : I → T₀ → ℝ}

abbrev closeMap {U : Type} (c : I → Point N) (d₀ : I → ℕ) (x y : Point N)
    (v : I → U) := fun i : Nearby c d₀ x y => v i.val

abbrev farMap {U : Type} (c : I → Point N) (d₀ : I → ℕ) (x y : Point N)
    (v : I → U) := fun i : Remote c d₀ x y => v i.val

omit [DecidableEq I] [Fintype I] [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem farMap_away (c : I → Point N) (d₀ : I → ℕ) (x y : Point N) :
    Outlying (farMap c d₀ x y c) (farMap c d₀ x y d₀) {x,y} := by
  intro j z hz
  have := j.property
  rcases hz with rfl|hz
  · exact le_of_not_gt (fun hh => this (Or.inl hh))
  obtain rfl : z = y := hz
  exact le_of_not_gt (fun hh => this (Or.inr hh))

omit [DecidableEq I] [Fintype I] in
theorem Waves.sectionOf (g : Waves A a c d₀ V) {J : Type} (e : J → I)
    (he : Function.Injective e) : Waves A a (c ∘ e) (d₀ ∘ e) (V ∘ e) :=
  ⟨g.coef,fun i => g.side (e i),fun i j hv => g.apart (e i) (e j) (he.ne hv),fun i => g.light (e i),
    fun i j => g.closed (e i) (e j)⟩

omit [DecidableEq I] in
theorem Waves.closeSum (g : Waves A a c d₀ V) (x y : Point N)
    (t : T₀) (ht : ∀ i, V i t = 0) (σ : Nearby c d₀ x y → T₀) :
    Admissible A (farMap c d₀ x y c) (farMap c d₀ x y d₀)
      (Bath.total (closeMap c d₀ x y V) σ) := by
  intro j
  unfold Bath.total
  apply Submodule.sum_mem
  intro i _
  rcases le_or_gt (d₀ j.val) (d₀ i.val) with h|h
  · exact g.simultaneous (i₀:=j.val) (j₀:=i.val) (fun he => j.property (he.symm ▸ i.property)) h (σ i) t (ht _)
  have hv := g.light i.val (σ i) t
  rw [ht,sub_zero] at hv
  exact hv.off (later_remote i j h) A

end Exciton.Boreas
