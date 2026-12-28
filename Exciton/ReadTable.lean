module

public import Exciton.ReadAdjacent
public import Exciton.ReservoirSpin

/-! The measured registers realize exactly the same probability laws used to choose the canonical tilt. -/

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


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}

open Reservoir
variable {t₁ C₁ : ℝ}

def bankLaw (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a : ℝ) :=
  components (beginAt (d:=d) (s:=s) (r:=r)) endAt a

def spineLaw (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a : ℝ) :=
  tower (Fan.count (Arm d) r) (strength a U ((motif d).coreRate s r hw hu))

def drivenHeat (a F : ℝ) := driver (N:=N) h hu hw a (a*F:ℝ)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem spine_data (ha : 0 < a) (F : ℝ) (o : Point N) :
    Models (loadAt (spineId s r o)) (drivenHeat h hu hw a F (spineId s r o))
      (spineLaw hu hw d s r a) (a*F) := by
  rw [drivenHeat,tree_driver]
  obtain ⟨d₀,hd⟩ := heat_law (((motif d).tree s r).connected hw hu) (majority_wins _ _)
    (count_width (Arm d) s r) ((motif d).mirror_ne s r) ha hu F
  unfold program
  dsimp only
  rw [hd]
  have hg : 0 < strength a U ((motif d).coreRate s r hw hu) := by
    exact mul_pos (mul_pos ha hu) (Complex.pos_iff.mp (bond_pos _ _ _ _ ((motif d).mirror_ne s r))).1
  rw [← located (F:=F) hg]
  exact tower_register ..

omit [∀ (i : Axis d), NeZero (N i)] in
theorem bank_data (ha : 0 ≤ a) (F : ℝ) (o : Point N) (i : Rack d s r) :
    Models (loadAt (bankId o i)) (drivenHeat h hu hw a F (bankId o i))
      (bankLaw d s r a i) (a*F) := by
  rw [drivenHeat,tray_driver]
  exact piece_register _ _ ha _

omit [∀ (i : Axis d), NeZero (N i)] in
theorem reading_eq (i : BlockId s r N) :
    bareRead D t₀ i = reading (loadAt i) (D i) (t₀*Complex.I) := by
  rw [bareRead,numberTag,reading]
  have he (x : Register i) : (loadAt i x:ℂ)*t₀*Complex.I = t₀*Complex.I*loadAt i x := by ring
  simp only [he]

end Atlas

end Exciton
