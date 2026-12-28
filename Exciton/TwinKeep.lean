module

public import Exciton.TwinRatio

/-! The two reciprocal radial weights are admissible after all remote shifts. -/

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

theorem Rings.slow (h : Rings S x y F G) (n : ℕ)
    (hx : gap m ≤ distance x z ∨ m = 0) (hy : gap m ≤ distance y z ∨ m = 0) :
    Slow m z (twinWeight F G n) := by
  intro o
  constructor
  · exact h.ratio (by tauto) (by tauto) _
  rw [range_rev]
  exact h.ratio (by tauto) (by tauto) _

theorem Same.twin (hs : Same S π₀) (x y : Point N) (m : ℕ) :
    Flat S (twinWeight (masks π₀ x) (masks π₀ y) m) := by
  have h (n : ℕ) : Flat S (Boreas.bonus (both (masks π₀ x) (masks π₀ y)) n) := by
    induction n with
    | zero => exact fun _ _ _ => ⟨rfl,rfl⟩
    | succ n ih =>
      intro z hz i
      simp only [Boreas.bonus,(ih z hz i).1,(ih z hz i).2,both,mem_union,masks_mem,(hs z hz i).1,
        (hs z hz i).2,and_self]
  intro z hz i
  simp only [twinWeight,focus,(h m z hz i).1,(h m z hz i).2,and_self]

variable {d₀ : I → ℕ}
omit [DecidableEq I] [Fintype I] in
theorem Seen.twin (hs : Seen c d₀ k₀ S Z₁) (ht : Stamp S π₀ n Y₀) (ho : Outlying c d₀ Y₀)
    (hx : x ∈ Y₀) (hy : y ∈ Y₀) (m : ℕ) :
    Keep S Z₁ (twinWeight (masks π₀ x) (masks π₀ y) m) := by
  have hr := ht.rings hx hy
  refine ⟨twin_pos _ _ _,ht.same.twin x y m,fun _ => hr.slow m (Or.inr rfl) (Or.inr rfl),?_⟩
  intro z j hj
  obtain ⟨i,_,rfl,rfl⟩ := hs.centers z j hj
  exact hr.slow m (Or.inl ((ho i x hx).trans_eq (rev ..))) (Or.inl ((ho i y hy).trans_eq (rev ..)))

theorem Keep.paired (hu : Keep S Z₁ u) (ha : Patch A S l) :
    Reciprocal (Panel A S Z₁ l) (weight u) (weight (fun z => (u z)⁻¹)) := by
  have ht (z) := mul_inv_cancel₀ (hu.pos z).ne'
  exact ⟨hu.panel A ha.frame,hu.inverse.panel A ha.frame,weight_inv ht,weight_dual ht⟩

end Exciton.Boreas
