module

public import Exciton.StrandRate

/-! The needed estimate for marks contains only enlarged cells and no exchange clocks. -/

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

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}
namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}
open scoped Classical

open Reservoir Knots
variable {K ε η ε' : ℝ}

def affordable (x C ε' η : ℝ) :=
  ∀ (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N)),
    let Q := markedCells h hu hw I R
    (ε')^(I.card+R.card) * D.charge x C Q ≤
      rebate (markCount d s r) ^ (I.card+R.card) * ∏ o ∈ touches h hu hw Q, D.initialSize η o

variable {x₀ c₀ : ℝ}

theorem pay (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ)
    (hc : Fine d s r hu hw D.a D.F K ε η) (hl : Whole D.order)
    (hu' : D.controlled x₀ c₀ ε') (hp : D.affordable x₀ c₀ ε' η)
    (hn : 0 < n₀) :
    Pay (markCount d s r) (occupied h hu hw) D.contribution (D.initialSize η) (jumps n₀) := by
  intro P S
  have he := hc.base.error.scale
  rw [contribution]
  split
  · have hm := D.portion_bound hN hd hl hc.base.field.1 hu' hn P.toLeft P.toRight S
    refine hm.trans ?_
    rw [prod_mul_distrib,← mul_assoc]
    have hh := hp P.toLeft P.toRight
    dsimp only at hh
    rw [card_toLeft_add_card_toRight] at hh
    rw [card_toLeft_add_card_toRight]
    exact mul_le_mul_of_nonneg_right hh (by unfold jumpScale; positivity)
  rw [norm_zero]
  exact mul_nonneg (pow_nonneg (rebate_pos _).le _) (prod_nonneg fun o _ => by
    unfold initialSize jumps jumpScale
    positivity)

theorem estimate (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ)
    (hc : Fine d s r hu hw D.a D.F K ε η) (hl : Whole D.order)
    (hu' : D.controlled x₀ c₀ ε') (hp : D.affordable x₀ c₀ ε' η)
    (hx : |D.z.re| ≤ 2) (hz : D.region) (hb : clear D.C) :
    ∀ᶠ n in atTop, ∀ B, ‖D.correction n B‖ ≤ ∏ o ∈ B, D.spent η o := by
  filter_upwards [late_fee (1024*D.a/s)] with n hn
  intro B
  have ha := hc.base.time
  have hm := D.standard_major hN hc hx hz hb hl hn.1
  have hh := (occupied_cover h hu hw).small (occupied_count h hu hw) hm
    (D.pay hN hd hc hl hu' hp hn.1) (fun _ => hn.2)
    (N:=ear n) (x:=volumeFee (1024*D.a/s)) (fun o => total_fee o (by positivity) hn.1) B
  simp only [D.local_spent] at hh
  exact hh

end Scene

end Atlas

end Exciton
