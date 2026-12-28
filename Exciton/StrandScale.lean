module

public import Exciton.PetalExpand
public import Exciton.ShoreBound
public import Exciton.ReadImage
public import Exciton.ReadCentral

/-! Site normalization with no division by a characteristic function. -/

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

def tagAt (o : Point N) :=
  nameOf D.center D.width (D.θ (spineId s r o)) (D.C o)

def meanCell := expected (spineLaw hu hw d s r D.a) (bankLaw d s r D.a) (D.a*D.F)
def shift := readShift d s r D.a D.F D.z
def signal := siteSignal hu hw d s r D.a D.F D.z

def base (o : Point N) :=
  D.tagAt o * (cellTrace D.driverAt o * Complex.exp (D.shift * D.meanCell))

def region := ∀ o, |(D.θ (spineId s r o)).im| ≤ 1

def initialSize (η : ℝ) (o : Point N) :=
  ‖D.base o‖ * (η/4) / Real.exp (4*volumeFee (1024*D.a/s))

def spent (η : ℝ) (o : Point N) := ‖D.base o‖ * (η/2)

theorem base_ne (ha : 0 < D.a) (hz : D.region) (hb : clear D.C) (o : Point N) :
    D.base o ≠ 0 :=
  mul_ne_zero (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/3).trans_le
    (hop_floor D.C (hz o) _ _ hb o)))
    (mul_ne_zero (alive_cell h hu hw ha D.F o) (Complex.exp_ne_zero _))

theorem with_bank (ha : 0 < D.a) (o : Point N) :
    idealAt h hu hw D.C D.θ D.a D.F D.z o * D.banks o =
      D.base o * bankOnly d s r D.a D.F D.z := by
  rw [idealAt,mul_assoc]
  change D.tagAt o * (baseAmp h hu hw D.a D.F D.z o *
    trayPart h hu hw D.a D.F D.z o) = _
  rw [tray_formula h hu hw ha,base,mul_assoc (D.tagAt o)]
  rfl

theorem lead_signal (hc : Fine d s r hu hw D.a D.F K ε η) (o : Point N) :
    D.leading o = D.base o * D.signal := by
  rw [leading,hc.prior_eq,mul_right_comm,D.with_bank hc.base.time,signal,signal_product]
  ring

theorem local_spent (η : ℝ) (o : Point N) :
    2*D.initialSize η o * Real.exp (4*volumeFee (1024*D.a/s)) = D.spent η o := by
  rw [initialSize,spent,mul_assoc,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  ring

theorem defect_cost (hc : Fine d s r hu hw D.a D.F K ε η)
    (hx : |D.z.re| ≤ 2) (hz : D.region) (hb : clear D.C) (o : Point N) :
    penalty D.driverAt D.C ε o * ‖numberTag loadAt D.clock (spineId s r o)‖ *
      ‖D.banks o‖ ≤ D.initialSize η o := by
  have ht := hc.per_cell h D.C D.θ hx hz hb o
  have he := (mul_le_mul_of_nonneg_right ht (norm_nonneg (D.banks o))).trans
    (le_of_eq (mul_right_comm ..))
  rw [← norm_mul,D.with_bank hc.base.time,norm_mul] at he
  have hh := hc.base.error.scale
  have ha : ‖bankOnly d s r D.a D.F D.z‖ ≤ 4 := hc.base.region.bank hc.arc hx
  rw [initialSize,le_div_iff₀ (Real.exp_pos _),mul_right_comm]
  refine he.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)

end Scene

end Atlas

end Exciton
