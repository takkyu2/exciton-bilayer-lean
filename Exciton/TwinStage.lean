module

public import Exciton.TwinCrest

/-! Growing both disks and retaining all prefix and block estimates. -/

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

structure Stage (A : ι → ℝ) (S T : Finset (Point N)) (x y : Point N) (m : ℕ)
    (l b : List (Wind N)) : Prop where
  patch : Patch A T (l++b)
  path : Pathway A S (twins x y) l b
  round : Round S T (twins x y)
  top : T ⊆ S ∪ Blocks (twins x y) (rad m)
  bottom : m = 0 ∨ Blocks (twins x y) (rad m) ⊆ T

theorem Voltage.stage (g : Voltage A x y n P τ) (h : Rings S x y F G)
    (hl : Patch A S l) (hm : m ≤ n) :
    ∃ T b, Stage A S T x y m l b ∧
      Schedule (weight (twinWeight F G n)) P τ b (gain 0 n) (gain m n) m := by
  induction m with
  | zero =>
    refine ⟨S,[],⟨by simpa,?_,Round.refl ..,subset_union_left,Or.inl rfl⟩,.stop (gain_pos ..)⟩
    intro t v he
    have he := List.append_eq_nil_iff.mp he.symm
    exact ⟨S,by simpa [he.1],Round.refl ..⟩
  | succ m ih =>
    obtain ⟨T,b,hb,hs⟩ := ih (by omega)
    let D := Blocks (twins x y) (rad (m+1))
    obtain ⟨b',hb'⟩ := march hb.patch (twins x y) (rad (m+1))
    have he : T ∪ D = S ∪ D :=
      Subset.antisymm (union_subset (hb.top.trans (union_subset_union Subset.rfl
        (blocks_inc _ (rad_mono (Nat.le_succ _))))) subset_union_right)
          (union_subset_union hb.round.1 Subset.rfl)
    have hu : Patch A (S ∪ D) (l++(b++b')) := by rw [← he,← List.append_assoc]; exact hb'.1
    have hc := g.crest h hb.patch hb'.1 (by omega : m ≤ n) hb.bottom
      (fun _ hp => Or.inr (h.support_later (m+1) hl hu hp))
    refine ⟨S ∪ D,b++b',⟨hu,hb.path.join hb'.path hb.round,round_full ..,Subset.rfl,
      Or.inr subset_union_right⟩,hs.join ?_⟩
    simpa using Schedule.step hb'.1.frame.suffix hc (gain_inc m n)
      (.stop (gain_pos (m+1) n))

end Exciton.Boreas
