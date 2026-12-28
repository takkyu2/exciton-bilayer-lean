module

public import Exciton.CragSuffix
public import Exciton.RidgeCover

/-! The tests that are kept at a stage, indexed by the centers already processed. -/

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


structure Keep (S : Finset (Point N)) (Z₁ : Set (Point N × ℕ)) (u : Point N → ℝ) : Prop where
  pos : ∀ x, 0 < u x
  flat : Flat S u
  base : ∀ x, Slow 0 x u
  prior : ∀ x m, (x,m) ∈ Z₁ → Slow m x u

def Panel (A : ι → ℝ) (S : Finset (Point N)) (Z₁ : Set (Point N × ℕ)) (l : List (Wind N))
    (X Y : Wind N →ₗ[ℝ] Wind N) :=
  (∃ u, Keep S Z₁ u ∧ X = weight u) ∧ Fits X Y (1/16) ∧
    ∃ t, Frame (l++t) ∧ (∀ p ∈ t, p ∈ zone A univ) ∧ Y = cov t

def more (Z₁ : Set (Point N × ℕ)) (c : I → Point N) (n : ℕ) :=
  Z₁ ∪ Set.range (fun i => (c i,n))

omit [∀ i, NeZero (N i)] in
theorem Keep.one (S : Finset (Point N)) (Z₁ : Set (Point N × ℕ)) :
    Keep S Z₁ (fun _ => 1) := by
  have hh (x : Point N) (m : ℕ) : Slow m x (fun _ => 1) := by
    intro y
    rw [mul_one,one_le_exp_iff]
    exact ⟨by linarith only [range_nn m x y],by linarith only [range_nn m x y]⟩
  exact ⟨fun _ => zero_lt_one,fun _ _ _ => ⟨rfl,rfl⟩,fun _ => hh _ _,fun _ _ _ => hh _ _⟩

theorem panel_id (A : ι → ℝ) (S : Finset (Point N)) (Z₁ : Set (Point N × ℕ))
    (hl : Frame l) : Panel A S Z₁ l LinearMap.id 0 := by
  refine ⟨⟨_,Keep.one S Z₁,?_⟩,?_,[],by simpa using hl,by simp,rfl⟩
  · apply LinearMap.ext
    intro p
    apply wind_ext
    simp
  intro x
  rw [LinearMap.zero_apply,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact sq_nonneg _

omit [∀ i, NeZero (N i)] in
theorem Keep.restrict (h : Keep T Z₂ u) (ht : S ⊆ T) (hz : Z₁ ⊆ Z₂) :
    Keep S Z₁ u :=
  ⟨h.pos,h.flat.mono ht,h.base,fun _ _ hx => h.prior _ _ (hz hx)⟩

end Exciton.Boreas
