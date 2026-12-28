module

public import Exciton.SlotCost
public import Exciton.PortPressure
public import Exciton.TrayModel

/-! Canonical pressure of the original physical lattice versus the explicit tilted array. The temperature scales with the weak hopping only. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

variable {ω a₅ : ℝ}

def microscopic (w : ℝ) (N : Axis d → ℕ) [∀ i, NeZero (N i)] (m : ℕ) (v β U : ℝ) (ρ : Axis d → ℝ) :=
  Tile.seamZ (fun i => side s r i * N i) (repeatCell (side s r) N (motifHop h w v)) m U β ρ

def absoluteShift (m : ℕ) (β a F : ℝ) :=
  baseline h hu hw hN a - a*F*magnetization s r N m - β*(building h hu hw N).offset

theorem pressure (d : Bool) (hω : 0 < ω) (ho : ω ≤ 1/2) (hs : 32 ≤ ω*s)
    {a : ℝ} (ha : 0 < a) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (N : Axis d → ℕ) [∀ i, NeZero (N i)],
    ∀ hN : ∀ i, 3 ≤ N i, (∀ i, Even (side s r i * N i)) →
    ∀ (m : ℕ) (β v : ℝ), Tile.Interior ω (Fintype.card (Sites s r N)) m →
    β*v^2 = a*U → |v| ≤ ε →
    ∀ (ρ : Axis d → ℝ) (F κ : ℝ), κ ≠ 0 →
    let z := blockZ h hu hw ρ N a κ F m
    0 < z ∧ |Real.log (microscopic h w N m v β U ρ) -
      absoluteShift h hu hw hN m β a F - Real.log z| ≤ C * |v| * Fintype.card (Point N) := by
  have : Nonempty (Plot d s r) := ⟨.inl true⟩
  obtain ⟨C,ε,hC,hε,hp⟩ := (complete h hu hw d).direct_pressure
    (broad h hu hw hω ho hs d) (mul_pos ha hu)
  refine ⟨C*Fintype.card (Plot d s r),ε,by positivity,hε,?_⟩
  intro N _ hN he m β v hm ht hv ρ F κ hk z
  obtain ⟨δ,hδ⟩ := sign_choice h hu hw hN he
  have hh := hp N hN m β v ρ hm ht hv δ (phaseAt h hu hw N ρ) (hδ ρ)
  dsimp only at hh
  rw [← motif_eq h hu hw d v,block_eq h hu hw hN ρ hδ he a F hk] at hh
  have hz : 0 < z := pos_of_mul_pos_right hh.1 (Real.exp_pos _).le
  refine ⟨hz,?_⟩
  have hl := hh.2
  rw [Real.log_mul (Real.exp_pos _).ne' hz.ne',Real.log_exp,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Plot d s r × Point N))),div_le_iff₀ (by positivity),Fintype.card_prod,Nat.cast_mul] at hl
  unfold absoluteShift
  rw [show C * (Fintype.card (Plot d s r):ℝ) * |v| * Fintype.card (Point N) =
      C * |v| * ((Fintype.card (Plot d s r):ℝ)*Fintype.card (Point N)) by ring]
  refine le_trans ?_ hl
  apply le_of_eq
  apply congrArg abs
  unfold microscopic z building
  ring

end Atlas

end Exciton
