module

public import Exciton.HelixFerry

/-! The same global phase for the product of symbol factors and the product of real exciton operators. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

open Helix

def gain (z : ℂ) : Option Letter → ℂ
  | none => 1
  | some a => Coupled.phase z a.charge

theorem gain_ne (z : ℂ) (c : Option Letter) : gain z c ≠ 0 := by
  cases c
  · exact one_ne_zero
  exact Complex.exp_ne_zero _

theorem name_change (z t : ℂ) (v κ : ℝ) (c : Option Letter) :
    nameOf v κ (t+z) c = gain z c * nameOf v κ t c := by
  cases c <;> simp only [nameOf,gain,markValue,Helix.pivot] <;> ring

theorem word_roll (o : Point N) (z : ℂ) (κ : ℝ) (c : Option Letter)
    (hc : c = none ∨ ∃ b e, c = some (.hop b e)) :
    gain z c • roll tally z (physicalLetter h hu hw o κ c) = physicalLetter h hu hw o κ c := by
  rcases hc with rfl|⟨b,e,rfl⟩
  · rw [physicalLetter,Helix.identity,gain,one_smul]
  rw [physicalLetter,Atlas.bare,← Complex.coe_smul,map_smul,signed_roll,gain,Letter.charge,
    smul_comm,smul_smul,smul_smul,mul_assoc,composition]
  simp [Coupled.phase]

def totalGain (z : ℂ) (C : Point N → Option Letter) := ∏ o, gain z (C o)

theorem symbol_roll (z : ℂ) (θ : Point N → ℂ) (C : Point N → Option Letter) :
    P.symbol (fun o => θ o + z) C = totalGain z C * P.symbol θ C := by
  simp only [symbol,labelValue,copyAngle,name_change,prod_mul_distrib,totalGain]

theorem words_roll (z : ℂ) (κ : ℝ) (hc : clear C) :
    totalGain z C • roll tally z (wordInsertion h hu hw κ C) = wordInsertion h hu hw κ C := by
  have he (Q : Finset (Point N)) :
      (∏ o ∈ Q, gain z (C o)) • roll tally z ((reports_letters h hu hw κ C).collect Q) =
        (reports_letters h hu hw κ C).collect Q := by
    induction Q using Finset.induction_on with
    | empty => simp [Reports.collect_empty,Helix.identity]
    | @insert i Q hi ih =>
      rw [prod_insert hi,(reports_letters h hu hw κ C).collect_insert hi,Helix.product,← smul_smul,
        ← Matrix.mul_smul,ih,← Matrix.smul_mul,physicalLetters,word_roll (h:=h) (hu:=hu) (hw:=hw) i z κ _ (hc i)]
  exact he univ

end Tide

end Atlas

end Exciton
