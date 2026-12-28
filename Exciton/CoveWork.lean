module

public import Exciton.CoveMove

/-! Translate the integer counting estimate to a pointwise inequality for a charged branch. -/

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

structure Front (A : ι → ℝ) (a : ι) (x y : Point N) (c₀ : I → Point N)
    (d₀ : I → ℕ) (V : I → Label → Wind N) (f₀ : I → Label → ℝ) : Prop where
  g : Waves A a c₀ d₀ V
  sparse : SparseTimes d₀
  near : ∀ i, nearRow c₀ d₀ x y i
  blank : ∀ i, V i none = 0
  free : ∀ i, f₀ i none = 0
  fee : ∀ i s, charge d₀ f₀ i s ≤ ‖whole A N (V i s)‖^2/2-2 ∨
      (charge d₀ f₀ i s = 0 ∧ V i s = 0)

theorem Suite.front (hs : Suite A Λ a F c e) (h : Ready B D R F L) (hc : Cold B D R Λ)
    (x y : Point N) :
    Front A a x y (closeMap c (genAt F) x y c) (closeMap c (genAt F) x y (genAt F))
      (closeMap c (genAt F) x y (shifts A Λ F e)) (closeMap c (genAt F) x y (fees F)) := by
  refine ⟨hs.waves.sectionOf (fun i : Nearby c (genAt F) x y => i.val) Subtype.val_injective,
    (hs.ahead h hc).sparse x y,fun i => i.property,fun _ => rfl,?_,
    fun i => hs.row_cost h hc i.val⟩
  intro i
  simp [closeMap,fees,bias]

def nearDrop (d₀ : I → ℕ) (σ : I → Label) := ∑ i, dropRate (d₀ i) (σ i)
def nearCost (d₀ : I → ℕ) (σ : I → Label) := ∑ i, shiftRate (d₀ i) (σ i)

theorem cost_nn_near (d₀ : I → ℕ) (σ : I → Label) : 0 ≤ nearCost d₀ σ := by
  apply sum_nonneg
  intro i _
  unfold shiftRate
  cases σ i <;> simp [bias]; positivity

theorem Front.work (h : Front A a x y c₀ d₀ V f₀) (σ : I → Label)
    (hp : Admissible A c₀ d₀ p) :
    -Bath.total f₀ σ + nearCost d₀ σ + nearDrop d₀ σ + ‖whole A N p‖^2/8 +
      ‖whole A N p‖^2/32 ≤ ‖whole A N (Bath.total V σ + p)‖^2/3+1 := by
  have he := h.g.energy h.sparse none h.blank σ (fun i => charge d₀ f₀ i (σ i))
    (fun i => h.fee i (σ i)) hp
  simp only [charge,← mul_sum,sum_add_distrib,sum_neg_distrib] at he
  unfold nearCost nearDrop Bath.total
  unfold Bath.total at he
  linarith only [he,sq_nonneg ‖whole A N p‖]

end Exciton.Boreas.Vortex
