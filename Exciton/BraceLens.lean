module

public import Exciton.BraceInsert
public import Exciton.StrandScale

/-! Size of the lens and local letters on the full microscopic Fock space. -/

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

variable {g v₃ C₀ X₀ : ℝ}

def rotorPrice (n : ℕ) : ℝ := ∑ j ∈ spanOf n, (3:ℝ)^j.natAbs * 4^j.natAbs

theorem rotor_nn (n : ℕ) : 0 ≤ rotorPrice n := sum_nonneg fun i _ => by positivity

theorem rotor_le {n : ℕ} (hv : Zone n v₃ g κ) (hz : |z.im| ≤ 1) :
    ‖rotor n κ z‖ ≤ rotorPrice n := by
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul (by simpa using Coupled.phase_le (-i) hz) (hv.wave_norm i)
    (norm_nonneg _) (by positivity)

theorem tree_norm (o : Point N) (M : Mat (TreeState d r)) :
    ‖treeEmbed h hu hw o M‖ ≤ ‖M‖ :=
  (building h hu hw N).insert_pair_norm (by simp [treePlace]) (treeIndex h hu hw o) M

theorem lens_le (o : Point N) (hv : Zone (Fan.count (Arm d) r) v₃ g κ)
    (hz : |z.im| ≤ 1) :
    ‖lens h hu hw o κ z‖ ≤ 2 + rotorPrice (Fan.count (Arm d) r) := by
  refine (norm_add_le ..).trans ((add_le_add le_rfl
    ((tree_norm h hu hw _ _).trans (norm_sub_le ..))).trans ?_)
  rw [norm_one,norm_one]
  linarith [rotor_le hv hz]

theorem physical_le (o : Point N) (hv : Zone (Fan.count (Arm d) r) v₃ g κ)
    (b : Option Letter) : ‖physicalLetter h hu hw o κ b‖ ≤
      4 * ((maxIsland (plan h hu hw d).piece:ℝ) + 1) := by
  have hc : (4:ℝ) ≤ 4 * ((maxIsland (plan h hu hw d).piece:ℝ) + 1) :=
    le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_left (by positivity))
  cases b with
  | none => rw [physicalLetter,norm_one]; exact le_trans (by norm_num : (1:ℝ) ≤ 4) hc
  | some l =>
    cases l with
    | pole i => exact (tree_norm h hu hw o _).trans ((hv.value_norm (.pole i)).trans hc)
    | hop i a =>
      have hk := (le_mul_of_one_le_right hv.scale.le
        (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans hv.length
      rw [physicalLetter,norm_smul,Real.norm_of_nonneg hv.scale.le]
      exact mul_le_mul hk ((bare_norm h hu hw o i a).trans
        (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) (by norm_num)

theorem collect_le {A : Point N → Mat (Fock (Sites s r N))}
    {Y : Point N → Mat (TreeState d r)} (ha : Reports h hu hw A Y)
    (hc : ∀ o, ‖A o‖ ≤ C₀) (Q : Finset (Point N)) :
    ‖ha.collect Q‖ ≤ C₀^Q.card := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert i Q hi ih =>
    rw [ha.collect_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (norm_mul_le ..).trans (mul_le_mul (hc i) ih (norm_nonneg _)
      ((norm_nonneg _).trans (hc i)))

end Atlas

end Exciton
