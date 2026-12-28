module

public import Exciton.CoveSum

/-! Separate a single main term from a signed countable sum without losing its coefficient. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {I : Type} [Fintype I] {d₀ : I → ℕ} {V : I → Label → Wind N}
    {f₀ : I → Label → ℝ} {c₀ : I → Point N}
    {T : Tail L J} {σ : I → Label} {r₀ : Wind N → ℝ}

variable {F₁ F₂ : ℕ → Finset (Point N)} {k : ℕ} {τ : Label}
    {z₀ : J × (ι → ℤ)}

variable {Z₀ M₀ C₀ : Wind N → ℝ} {S₀ : Wind N → Prop}

theorem dominant_term {D E : Type} [Fintype D] {g h : D → E → ℝ}
    {u v K : ℝ} (o : D) (z : E)
    (hg : HasSum (fun a => ∑ i, g i a) u) (hh : HasSum (fun a => ∑ i, h i a) v)
    (hk : ∀ i a, g i a ≤ h i a*K) (he : h o z = 1) :
    u ≤ g o z + (v-1)*K := by
  classical
  have hr (i : D) (a : E) : g i a + (if a = z then if i = o then K-g o z else 0 else 0)
      ≤ h i a*K := by
    by_cases ha : a = z
    · subst a
      by_cases hi : i = o
      · subst i; simp [he]
      simp only [ite_true,hi,ite_false,add_zero]
      exact hk i z
    simpa [ha] using hk i a
  have hd := hasSum_ite_eq z (K-g o z)
  have hp := hg.add hd
  have ht := hh.mul_right K
  have hu : u + (K-g o z) ≤ v*K := by
    refine hasSum_le (fun a => ?_) hp ht
    have hi := sum_le_sum (s:=univ) fun i _ => hr i a
    rw [sum_add_distrib,← sum_mul] at hi
    by_cases ha : a = z <;> simpa [ha] using hi
  linarith only [hu]

theorem dominated_lower {D E : Type} [Fintype D] {g h : D → E → ℝ}
    {u v K : ℝ} (o : D) (z : E)
    (hg : HasSum (fun a => ∑ i, g i a) u) (hh : HasSum (fun a => ∑ i, h i a) v)
    (hk : ∀ i a, |g i a| ≤ h i a*K) (he : h o z = 1) :
    g o z - (v-1)*K ≤ u := by
  have hg' : HasSum (fun a => ∑ i, -g i a) (-u) := by simpa only [sum_neg_distrib] using hg.neg
  have hp := dominant_term (g:=fun i a => -g i a) o z hg' hh
    (fun i a => (neg_le_abs _).trans (hk i a)) he
  linarith only [hp]

end Exciton.Boreas.Vortex
