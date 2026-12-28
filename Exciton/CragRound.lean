module

public import Exciton.CragChart

/-! The choices of the local and dual spatial weights for one scale. -/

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

variable {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}


def order (Z₁ : Set (Point N × ℕ)) (c : I → Point N) (n : ℕ) :=
  ∀ z m, (z,m) ∈ Z₁ → m < n ∧ ∀ i, gap m ≤ distance z (c i)

structure RoundData (A : ι → ℝ) (a : ι) (S : Finset (Point N)) (Z₁ : Set (Point N × ℕ))
    (n : ℕ) (c : I → Point N) (π₀ : Point N → Point N) : Prop where
  coef : Coeff A
  side : ∀ _ : I, rad n ≤ N a
  pos : 0 < n
  sep : Separated c n
  old : order Z₁ c n
  stamp : Stamp S π₀ n (Set.range c)

def windows (π₀ : Point N → Point N) (c : I → Point N) := fun i => masks π₀ (c i)
def coats (π₀ : Point N → Point N) (c : I → Point N) (n : ℕ) := fun i => coat n c π₀ (c i)

variable (g : RoundData A a S Z₁ n c π₀)
include g

theorem RoundData.scene :
    Scene A (S ∪ Blocks c (rad n)) c n (windows π₀ c) (coats π₀ c n) :=
  ⟨g.coef,g.sep,fun i => g.stamp.band ⟨i,rfl⟩,fun i => g.stamp.coat c (c i),
    fun i => ⟨a,nest_final (g.side i) g.stamp ⟨i,rfl⟩⟩⟩

theorem RoundData.flat (i : I) : Flat (S ∪ Blocks c (rad n)) (coats π₀ c n i) :=
  (g.stamp.equal g.sep).flat _

theorem RoundData.keep (i : I) :
    Keep S Z₁ (escape (coats π₀ c n i) (windows π₀ c i) n) := by
  have hb := g.scene.band i
  have hc := g.scene.coat i
  have hp := focus_pos hc.pos (windows π₀ c i) n
  refine ⟨fun x => inv_pos.mpr (hp x),g.stamp.same.escape _ _
    ((g.flat i).mono subset_union_left),fun x => ?_,fun z m hz => ?_⟩
  · exact (hb.slow hc g.pos (Or.inr rfl)).inv hp
  obtain ⟨hm,hd⟩ := g.old z m hz
  exact (hb.slow hc hm (Or.inl ((hd i).trans_eq (rev z (c i))))).inv hp

end Exciton.Boreas
