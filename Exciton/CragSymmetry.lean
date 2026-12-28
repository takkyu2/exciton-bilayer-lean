module

public import Exciton.CragTake

/-! Reversal of all labels gives a vanishing derivative on every admissible direction. -/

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

variable {d₀ : I → ℕ} {k₀ : ℕ} {f₀ : I → T₀ → ℝ}

variable {φ : Wind N → ℝ} {g₀ : Wind N → Wind N}
    {H : Wind N → Wind N →ₗ[ℝ] Wind N}
variable [Fintype T₀] [Nonempty T₀]

def Symmetric (V : I → T₀ → Wind N) (f : I → T₀ → ℝ) :=
  ∃ τ : I → Equiv.Perm T₀, (∀ i s, V i (τ i s) = -V i s) ∧ ∀ i s, f i (τ i s) = f i s

theorem Waves.center (g : Waves A a c d₀ V) (h : Symmetric V f₀)
    (hφ : MildField φ α) (he : α ≤ 1/64) (he' : ∀ p, φ (-p) = φ p) :
    ∃ l φ' g' H', Patch A univ l ∧ Jet φ' g' H' (1/16) ∧
      (∀ p, Admissible A c d₀ p → pool l (addFields (Bath.total V) (Bath.total f₀) (shell φ))
          p = shell φ' (whole A N p)) ∧
      ∀ p, Admissible A c d₀ p → dot (whole A N p) (g' 0) = 0 := by
  obtain ⟨k,_,l,hq,hs,hr⟩ := g.complete f₀
  have hd : 2*α+toll k ≤ 1/16 := by linarith only [he,toll_le k]
  obtain ⟨τ,h₁,h₂⟩ := h
  let e : Equiv.Perm (I → T₀) := Equiv.piCongrRight τ
  have h₃ (σ : I → T₀) : Bath.total V (e σ) = -Bath.total V σ := by
    rw [Bath.total,Bath.total,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => h₁ i (σ i)
  have h₄ (σ : I → T₀) : Bath.total f₀ (e σ) = Bath.total f₀ σ :=
    sum_congr rfl fun i _ => h₂ i (σ i)
  obtain ⟨_,g',H',j,h₅,h₆⟩ := hr.even (hφ.start he A) hd he' e h₃ h₄
  exact ⟨l,_,g',H',hq,j.enlarge hd,fun p hp => h₅ p (hs p hp),fun p hp => h₆ p (hs p hp)⟩

omit [DecidableEq I] [Fintype I] in
theorem Admissible.add (h : Admissible A c d₀ p) (h' : Admissible A c d₀ q) :
    Admissible A c d₀ (p+q) := fun i => (zone A _).add_mem (h i) (h' i)

omit [DecidableEq I] [Fintype I] in
theorem Admissible.neg (h : Admissible A c d₀ p) :
    Admissible A c d₀ (-p) := fun i => (zone A _).neg_mem (h i)

omit [DecidableEq I] [Fintype I] in
theorem admissible_zero (A : ι → ℝ) (c : I → Point N) (d₀ : I → ℕ) :
    Admissible A c d₀ 0 := fun _ => (zone A _).zero_mem

end Exciton.Boreas
