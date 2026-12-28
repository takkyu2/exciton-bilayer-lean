module

public import Exciton.DeskCut
public import Exciton.SlotDifference

/-! Exact angular and number grids for the physical charges, with arbitrary observables at the thermal cut. -/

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

variable {M L : ℕ}

def reader (κ : ℝ) : ∀ j : BlockId s r N, ℂ → Mat (Register j)
  | .inl _, z => rotor (Fan.count (Arm d) r) κ z
  | .inr _, _ => 1

omit [NeZero s] [NeZero r] [∀ (i : Axis d), NeZero (N i)] in
theorem reads (κ : ℝ) (hL : 2 * Fan.count (Arm d) r < L) (j : BlockId s r N) :
    ∑ k, reader κ j (mesh L k) = (L:ℂ) • 1 := by
  rcases j with o|⟨o,i⟩
  · exact rotor_sum _ _ hL
  change (∑ _ : Fin L, (1 : Mat (Finset (Bin i)))) = (L:ℂ) • 1
  ext x y
  rw [Matrix.sum_apply,Matrix.smul_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,smul_eq_mul]

include h hu hw in
theorem grid_number (hM : Fintype.card (Sites s r N) < M)
    {m : ℕ} (hm : m ≤ Fintype.card (Sites s r N)) (σ : Board s r N) :
    ∃ a : ℤ, (a:ℝ) = boardCharge σ - magnetization s r N m ∧ a.natAbs < M := by
  let D := building h hu hw N
  let u := basis h hu hw N σ
  have hu' : D.filling u ≤ Fintype.card (Sites s r N) := by
    rw [← Fintype.card_congr (Equiv.ofBijective D.atSite D.bijective),Fintype.card_sigma]
    exact sum_le_sum fun i _ => (band_hi (u i)).trans (card_le_univ _)
  refine ⟨(D.filling u:ℤ)-m,?_,by omega⟩
  rw [number_law h hu hw,magnetization]
  push_cast
  dsimp only [D,u]
  ring

include h hu hw in
theorem cut_average (hM : Fintype.card (Sites s r N) < M) (hL : 2 * Fan.count (Arm d) r < L)
    {m : ℕ} (hm : m ≤ Fintype.card (Sites s r N)) (κ : ℝ) (H : Mat (Board s r N)) :
    ∑ j : Fin M, ∑ θ : BlockId s r N → Fin L,
        matrixSample loadAt (reader κ) (magnetization s r N m) (mesh M j) (mesh L ∘ θ) H =
    (L:ℂ)^Fintype.card (BlockId s r N) * (M:ℂ) *
      fixedTrace boardCharge (magnetization s r N m) H :=
  full_average _ _ (reads κ hL) _ (grid_number (h:=h) (hu:=hu) (hw:=hw) hM hm) _

end Atlas

end Exciton
