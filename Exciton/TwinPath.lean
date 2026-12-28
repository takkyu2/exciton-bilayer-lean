module

public import Exciton.TwinSchedule

/-! Prefix geometry is closed under any sequence of concentric growth steps. -/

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

def Pathway (A : ι → ℝ) (S : Finset (Point N)) (c : I → Point N)
    (l b : List (Wind N)) :=
  ∀ t v, b = t++v → ∃ T, Patch A T (l++t) ∧ Round S T c

omit [DecidableEq I] in
theorem Round.refl (S : Finset (Point N)) (c : I → Point N) : Round S S c :=
  ⟨Subset.rfl,fun _ => Or.inr subset_union_left⟩

omit [DecidableEq I] in
theorem Round.trans (h : Round S T c) (h' : Round T W c) : Round S W c := by
  refine ⟨h.1.trans h'.1,fun m => ?_⟩
  rcases h.2 m with h₁|h₁
  · exact Or.inl (h₁.trans h'.1)
  rcases h'.2 m with h₂|h₂
  · exact Or.inl h₂
  exact Or.inr (h₂.trans (union_subset h₁ subset_union_right))

omit [DecidableEq I] in
theorem Pathway.join (h : Pathway A S c l b) (h' : Pathway A T c (l++b) t₀)
    (ht : Round S T c) : Pathway A S c l (b++t₀) := by
  intro t v he
  rcases List.append_eq_append_iff.mp he with ⟨d,hd,hv⟩|⟨d,hd,_⟩
  · obtain ⟨U,hq,hr⟩ := h' _ _ hv
    rw [hd,← List.append_assoc]
    exact ⟨U,hq,ht.trans hr⟩
  exact h _ _ hd

omit [DecidableEq I] in
theorem March.path (h : March A S c r l b) : Pathway A S c l b := by
  intro t v he
  obtain ⟨T,hq,hr,_⟩ := h.2 t v he
  exact ⟨T,hq,hr⟩

omit [DecidableEq I] in
theorem round_full (S : Finset (Point N)) (c : I → Point N) (r : ℕ) :
    Round S (S ∪ Blocks c r) c := by
  refine ⟨subset_union_left,fun m => ?_⟩
  rcases le_total m r with hm|hm
  · exact Or.inl ((blocks_inc c hm).trans subset_union_right)
  exact Or.inr (union_subset_union Subset.rfl (blocks_inc _ hm))

end Exciton.Boreas
