module

public import Exciton.CoveDistribute

/-! Calculate all factors at the central sign and winding. -/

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


theorem piece_unit (T : Tail L J) (d₀ : I → ℕ) (n : ℕ) :
    pieceCost A Λ T d₀ n (fun _ => none) (T.base,0) = 1 := by
  classical
  simp [pieceCost,comet,Tail.tiltFee,nearDrop,dropRate,bias,T.zeroFee,remnant,lattice,
    T.field_base,winding_zero]

theorem Front.unit (h : Front A a x y c₀ d₀ V f₀) (T : Tail L J)
    (f : Wind N → ℝ) (Λ : ℝ) :
    share A Λ V f₀ T f (fun _ => none) (T.base,0) = f 0 := by
  simp [share,T.zeroFee,remnant,lattice,T.field_base,winding_zero,Bath.total,h.blank,h.free]

end Exciton.Boreas.Vortex
