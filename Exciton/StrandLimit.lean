module

public import Exciton.StrandCenter
public import Exciton.StrandRate

/-! Taking the Trotter grid limit after extracting the unperturbed cosine density. -/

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

def ratio (hN : ∀ i, 3 ≤ N i) (m : ℕ) := D.exactRead m / D.reference hN m

def terms (n : ℕ) := polynomial D.leading (D.correction n) / ∏ o, D.base o

theorem ratio_limit (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ)
    (ha : D.β*D.v^2 = D.a*U) (hk : D.width ≠ 0) (hl : Whole D.order) (m : ℕ)
    (hm : D.centered m) (hc : Fine d s r hu hw D.a D.F K ε η)
    (hx : |D.z.re| ≤ 2) (hz : D.region) (hb : clear D.C) :
    Tendsto D.terms atTop (𝓝 (D.ratio hN m)) := by
  have hp := D.late_pulse hN hc hx hz hb hl
  have ht := D.polynomial_limit hN hd ha hk hl m hp
  have hw := (((D.free_limit hN).mul_const (∏ o, D.base o)).const_mul (D.sourceWeight hN m))
  rw [D.center_exact hN m hm] at hw
  refine (ht.div hw (D.reference_ne hc.base.time hz hb hN m)).congr' ?_
  filter_upwards [hp] with n hn
  have hf : D.freePart n ≠ 0 := free_ne hn _
  have he : D.sourceWeight hN m ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  rw [Pi.div_apply,terms,mul_div_mul_left _ _ he,mul_div_mul_left _ _ hf]

def cluster (n : ℕ) := unitize (D.correction n) D.leading

theorem leading_ne (hc : Fine d s r hu hw D.a D.F K ε η)
    (hx : ‖D.z‖ ≤ 2) (hz : D.region) (hb : clear D.C) (o : Point N) :
    D.leading o ≠ 0 := by
  rw [D.lead_signal hc]
  exact mul_ne_zero (D.base_ne hc.base.time hz hb o) (hc.signal_ne hx)

theorem central_terms (hc : Fine d s r hu hw D.a D.F K ε η)
    (hx : ‖D.z‖ ≤ 2) (hz : D.region) (hb : clear D.C) (n : ℕ) :
    D.terms n = sumAt (D.cluster n) univ * D.signal ^ Fintype.card (Point N) := by
  have hp : (∏ o, D.leading o) = (∏ o, D.base o) * D.signal ^ Fintype.card (Point N) := by
    simp only [D.lead_signal hc,prod_mul_distrib,prod_const,card_univ]
  have hn := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => D.base_ne hc.base.time hz hb i)
  rw [terms,scale_sum _ (D.leading_ne hc hx hz hb),hp,mul_assoc,mul_div_cancel_left₀ _ hn,mul_comm]
  rfl

end Scene

end Atlas

end Exciton
