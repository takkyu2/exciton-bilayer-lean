module

public import Exciton.CoveMaps

/-! The accumulated projected energy of all nearby signed choices. -/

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

omit [DecidableEq I] in
theorem Waves.energy (g : Waves A a c d₀ V) (hs : SparseTimes d₀)
    (t : T₀) (ht : ∀ i, V i t = 0) (σ : I → T₀) (r : I → ℝ)
    (hr : ∀ i, r i ≤ ‖whole A N (V i (σ i))‖^2/2-2 ∨ (r i = 0 ∧ V i (σ i) = 0))
    (hp : Admissible A c d₀ p) :
    ∑ i, r i + (‖whole A N p‖^2/2 - 2) ≤
      ‖whole A N (Bath.total V σ + p)‖^2 := by
  have hv (i : I) : Light (c i) (clock (d₀ i)) (limit (d₀ i)) (V i (σ i)) := by
    simpa only [ht i,sub_zero] using g.light i (σ i) t
  unfold Bath.total
  rw [map_add,map_sum]
  refine le_trans (add_le_add ?_ le_rfl) (hs.append (fun i _ =>
    (hv i).interact g.coef (g.side i) (hp i)))
  apply hs.energy
  · intro i j hn hj
    exact (hv i).interact g.coef (g.side i) (g.simultaneous hn hj (σ j) t (ht j))
  exact fun i => (hr i).imp_right fun hh => ⟨hh.1,by rw [hh.2,map_zero]⟩

end Exciton.Boreas
