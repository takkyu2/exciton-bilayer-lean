module

public import Exciton.SlotLoad

/-! The physical canonical number equals a single sum of centered charges over the registers. -/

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

def loadAt : (i : BlockId s r N) → Register i → ℝ
  | .inl _, p => Coupled.coord p.1 + Coupled.coord p.2
  | .inr (_,i), p => Reservoir.ordinate (X:=Bin i) p

def boardCharge (σ : Board s r N) := ∑ i, loadAt i (σ i)

theorem sum_trays (σ : Board s r N) (o : Point N) :
    ∑ l, quantum h hu hw σ (lonePlace o l) =
    ∑ i, Reservoir.ordinate (trayState σ o i) := by
  rw [← (Equiv.sigmaFiberEquiv (rackOf (d:=d) (s:=s) (r:=r))).sum_comp
    (fun l => quantum h hu hw σ (lonePlace o l)), Fintype.sum_sigma]
  refine sum_congr rfl ?_
  intro i _
  change ∑ l : Bin i, quantum h hu hw σ (lonePlace o l.val) = _
  simp only [on_single h hu hw σ o i,Finset.sum_sub_distrib]
  rw [← Finset.sum_filter]
  have ht : (univ.filter fun l => l ∈ trayState σ o i) = trayState σ o i := by ext; simp
  rw [ht]
  simp [Reservoir.ordinate,div_eq_mul_inv]

theorem cell_load (σ : Board s r N) (o : Point N) :
    ∑ a, quantum h hu hw σ (a,o) = loadAt (.inl o) (σ (.inl o)) +
      ∑ i, loadAt (.inr (o,i)) (σ (.inr (o,i))) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool]
  have hzero : ∑ e : Duo d s r, quantum h hu hw σ (.inr (.inl e),o) = 0 :=
    sum_eq_zero fun e _ => on_dimer h hu hw σ o e
  rw [hzero,zero_add]
  exact congrArg₂ (· + ·)
    ((congrArg₂ (· + ·) (on_tree h hu hw σ o true) (on_tree h hu hw σ o false)).trans
      (add_comm ..)) (sum_trays h hu hw σ o)

theorem number_law (σ : Board s r N) :
    boardCharge σ =
    ((building h hu hw N).filling (basis h hu hw N σ):ℝ) - Fintype.card (Sites s r N)/2 := by
  rw [show basis h hu hw N σ = writeBoard h hu hw σ from rfl,← placed_number h hu hw,
    Fintype.sum_prod_type,Finset.sum_comm]
  simp only [cell_load h hu hw σ,boardCharge,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Finset.sum_add_distrib]

end Atlas

end Exciton
