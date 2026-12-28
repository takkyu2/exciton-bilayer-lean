module

public import Exciton.TwinStage

/-! Complete integration of all remaining gradients in logarithmically many blocks. -/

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

theorem Voltage.finish (g : Voltage A x y n P τ) (h : Rings S x y F G)
    (hl : Patch A S l) :
    ∃ b, Patch A univ (l++b) ∧ Pathway A S (twins x y) l b ∧
      Schedule (weight (twinWeight F G n)) P τ b (gain 0 n) 2 (n+1) := by
  obtain ⟨T,b,hb,hs⟩ := g.stage h hl le_rfl
  obtain ⟨b',hb'⟩ := march hb.patch (twins x y) (∑ i, N i)
  have he : T ∪ Blocks (twins x y) (∑ i, N i) = univ := by
    apply eq_univ_of_forall
    intro z
    refine mem_union_right _ (blocks_mem.mpr ⟨true,?_⟩)
    exact sum_le_sum fun i _ => (min_le_left _ _).trans (ZMod.val_lt _).le
  have hc := g.crest h hb.patch hb'.1 le_rfl hb.bottom (fun _ _ => Or.inl rfl)
  refine ⟨b++b',by rw [← he,← List.append_assoc]; exact hb'.1,
    hb.path.join hb'.path hb.round,hs.join ?_⟩
  simpa using Schedule.step hb'.1.frame.suffix hc
    (by rw [gain_self]; norm_num : 7*gain n n ≤ 5*2) (.stop (by norm_num))

end Exciton.Boreas
