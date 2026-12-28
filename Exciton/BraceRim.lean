module

public import Exciton.BraceLens

/-! Product bound for the untouched readout registers in an enlarged occupied cell. -/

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

variable {g v₃ C₀ X₀ : ℝ}

def startSize (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :=
  let n := Fan.count (Arm d) r
  Real.exp ((n:ℝ)*6) * rotorPrice n * 4 *
    ∏ i : Rack d s r, Real.exp ((Fintype.card (Bin i):ℝ)/2*6)

def dimCell (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :=
  (Fintype.card (TreeState d r):ℝ) *
    ∏ i : Rack d s r, (Fintype.card (Finset (Bin i)):ℝ)

theorem spine_le (hv : Zone (Fan.count (Arm d) r) D.center g D.width)
    (ht : ‖D.clock‖ ≤ 6) (hz : D.region) (o : Point N) :
    let n := Fan.count (Arm d) r
    ‖D.start (spineId s r o)‖ ≤ Real.exp ((n:ℝ)*6) * rotorPrice n * 4 := by
  intro n
  have hi := (Complex.abs_im_le_norm D.clock).trans ht
  have hh := (tag_bound loadAt D.clock (spineId s r o) (n:=(n:ℝ)) (fun p => spin_charge _ p)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)))
  have he : ‖observe s r D.width D.C (spineId s r o)‖ ≤ 4 := by
    change ‖silent n D.width (D.C o)‖ ≤ 4
    cases D.C o with
    | none => rw [silent,norm_one]; norm_num
    | some l => exact hv.value_norm l
  have hn := rotor_nn n
  rw [start,initialRead,cutTag]
  exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul hh (rotor_le hv (hz o)) (norm_nonneg _) (by positivity))) he
    (norm_nonneg _) (by positivity))

theorem bank_le (ht : ‖D.clock‖ ≤ 6) (o : Point N) (i : Rack d s r) :
    ‖D.start (bankId o i)‖ ≤ Real.exp ((Fintype.card (Bin i):ℝ)/2*6) := by
  have hi := (Complex.abs_im_le_norm D.clock).trans ht
  have hh := tag_bound loadAt D.clock (bankId o i)
    (n:=(Fintype.card (Bin i):ℝ)/2) (fun p => Reservoir.ordinate_bound p)
  change ‖numberTag loadAt D.clock (bankId o i) * 1 * 1‖ ≤ _
  rw [Matrix.mul_one,Matrix.mul_one]
  exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (by positivity)))

theorem rim_le (hv : Zone (Fan.count (Arm d) r) D.center g D.width)
    (ht : ‖D.clock‖ ≤ 6) (hz : D.region) (B : Finset (Point N)) :
    ‖Partitioned.slice (registers s r B) D.start‖ ≤ startSize d s r ^ B.card := by
  apply (slice_norm ..).trans
  rw [register_prod,← prod_const]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro o _
  have hn := rotor_nn (Fan.count (Arm d) r)
  exact mul_le_mul (D.spine_le hv ht hz o)
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => D.bank_le ht o i))
    (by positivity) (by positivity)

theorem volume_eq (s r : ℕ) [NeZero s] [NeZero r] (B : Finset (Point N)) :
    ‖volume Register (registers s r B)‖ = dimCell d s r ^ B.card := by
  rw [volume,norm_prod,register_prod,← prod_const]
  refine prod_congr rfl fun o _ => ?_
  simp only [Complex.norm_natCast]
  rfl

end Scene

end Atlas

end Exciton
