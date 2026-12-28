module

public import Exciton.CoveEnergy

/-! Split at the two observation sites, keeping at most two nearby centers at each generation. -/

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

abbrev nearRow (c : I → Point N) (d₀ : I → ℕ) (x y : Point N) (i : I) :=
  distance (c i) x < gap (clock (d₀ i)) ∨ distance (c i) y < gap (clock (d₀ i))

abbrev Nearby (c : I → Point N) (d₀ : I → ℕ) (x y : Point N) :=
  {i // nearRow c d₀ x y i}

abbrev Remote (c : I → Point N) (d₀ : I → ℕ) (x y : Point N) :=
  {i // ¬ nearRow c d₀ x y i}

def ClearAhead (c : I → Point N) (d₀ : I → ℕ) :=
  ∀ i j, i ≠ j → d₀ i ≤ d₀ j → 8*gap (clock (d₀ i)) ≤ distance (c i) (c j)

omit [DecidableEq I] [Fintype I] in
theorem ClearAhead.unique (hc : ClearAhead c d₀) (hi : distance (c i₀) x < gap (clock (d₀ i₀)))
    (hj : distance (c j₀) x < gap (clock (d₀ j₀))) (h : d₀ i₀ = d₀ j₀) : i₀ = j₀ := by
  by_contra hh
  have hm := hc _ _ hh h.le
  have he := tri (c i₀) x (c j₀)
  rw [rev x] at he
  rw [← h] at hj
  omega

omit [DecidableEq I] [Fintype I] in
theorem half_sum (S : Finset I) (k : I → ℕ) (hi : Set.InjOn k S) :
    ∑ i ∈ S, (1/2:ℝ)^k i ≤ 2 := by
  rw [← sum_image (f:=fun n => (1/2:ℝ)^n) hi]
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (h.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans
    (by rw [h.tsum_eq]; norm_num)

omit [DecidableEq I] [DecidableEq ι] in
theorem ClearAhead.sparse (hc : ClearAhead c d₀) (x y : Point N) :
    SparseTimes (fun i : Nearby c d₀ x y => d₀ i.val) := by
  classical
  let k := fun i : Nearby c d₀ x y => d₀ i.val
  let P := fun i : Nearby c d₀ x y => distance (c i.val) x < gap (clock (k i))
  have h₁ : Set.InjOn k (univ.filter P) := fun i hi j hj e =>
    Subtype.ext (hc.unique (mem_filter.mp hi).2 (mem_filter.mp hj).2 e)
  have h₂ : Set.InjOn k (univ.filter fun i => ¬ P i) := fun i hi j hj e =>
    Subtype.ext (hc.unique (i.property.resolve_left (mem_filter.mp hi).2)
      (j.property.resolve_left (mem_filter.mp hj).2) e)
  unfold SparseTimes
  rw [← sum_filter_add_sum_filter_not univ P]
  exact (add_le_add (half_sum _ k h₁) (half_sum _ k h₂)).trans (by norm_num)

end Exciton.Boreas
