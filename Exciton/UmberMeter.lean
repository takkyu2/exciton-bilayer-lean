module

public import Exciton.UmberTrace
public import Exciton.UmberRotor
public import Exciton.LustreWeight

/-! Conjugation of the actual microscopic measurements, including physical transverse letters. -/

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


open Reservoir
variable {ψ : ℂ} {t₀ t₁ : Point N → ℝ}

theorem bar_meter (κ : ℝ) (t : Point N → ℝ) :
    bar (fullMeter h hu hw κ (realLift t)) = fullMeter h hu hw κ (realLift (-t)) := by
  have hh (o : Point N) : bar (lenses h hu hw κ (realLift t) o) =
      lenses h hu hw κ (realLift (-t)) o := by
    simp only [lenses,lens,bar_add,bar_one,treeEmbed,Layout.real_pair,bar_sub,realLift,
      Coupled.rotor_real,Pi.neg_apply,Complex.ofReal_neg]
  have he (Q : Finset (Point N)) :
      bar ((reports_lens h hu hw κ (realLift t)).collect Q) =
        (reports_lens h hu hw κ (realLift (-t))).collect Q := by
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert o Q ho ih =>
      refine (congrArg bar ((reports_lens h hu hw κ (realLift t)).collect_insert ho)).trans
        (Eq.trans ?_ ((reports_lens h hu hw κ (realLift (-t))).collect_insert ho).symm)
      exact (bar_mul ..).trans (congrArg₂ (· * ·) (hh o) ih)
  exact he univ

theorem bar_word (κ : ℝ) (C : Point N → Option Letter) :
    bar (wordInsertion h hu hw κ C) = wordInsertion h hu hw κ C := by
  have hh (o : Point N) : bar (physicalLetters h hu hw κ C o) =
      physicalLetters h hu hw κ C o := by
    rw [physicalLetters]
    cases C o with
    | none => exact bar_one
    | some z =>
      cases z with
      | hop b e => simp only [physicalLetter,bare,Layout.singing,bar_smul,bar_sum,
          bar_csmul,color_bar,bar_ferry]
      | pole b => simp only [physicalLetter,treeEmbed,Layout.real_pair,Letter.value,
          bar_smul,Coupled.axis_real]
  have hl := reports_letters h hu hw κ C
  exact noncommProd_induction univ (physicalLetters h hu hw κ C) (fun _ _ _ _ ho => hl.apart ho)
    (fun x => bar x = x) (fun _ _ h k => by rw [bar_mul,h,k]) bar_one fun o _ => hh o

theorem inter_word (κ : ℝ) (C : Point N → Option Letter) :
    interchange (Sites s r N) (wordInsertion h hu hw κ C) = wordInsertion h hu hw κ C := by
  have hh (o : Point N) : interchange (Sites s r N) (physicalLetters h hu hw κ C o) =
      physicalLetters h hu hw κ C o := by
    rw [physicalLetters]
    cases C o with
    | none => exact map_one _
    | some z =>
      cases z with
      | hop b e => simp only [physicalLetter,bare,Layout.singing,interchange_real,map_sum,
          map_smul,inter_ferry]
      | pole b => simp only [physicalLetter,treeEmbed,Layout.inter_pair]
  have hl := reports_letters h hu hw κ C
  exact noncommProd_induction univ (physicalLetters h hu hw κ C) (fun _ _ _ _ ho => hl.apart ho)
    (fun x => interchange (Sites s r N) x = x) (fun _ _ h k => by rw [map_mul,h,k])
    (map_one _) fun o _ => hh o


end Atlas

end Exciton
