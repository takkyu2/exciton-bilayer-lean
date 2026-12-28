module

public import Exciton.ChorusTree

/-! Transverse measurements use bare site pair operators. Only longitudinal letters use the embedded matrix. -/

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
variable {Q Q' : Finset (Point N)} {κ₀ : ℝ} {z : ℂ}
  {θ : Point N → ℂ} {L : ℕ}

variable {A B : Point N → Mat (Fock (Sites s r N))} {Y W : Point N → Mat (TreeState d r)}

def physicalLetter (o : Point N) (κ : ℝ) : Option Letter → Mat (Fock (Sites s r N))
  | none => 1
  | some (.hop b e) => κ • bare h hu hw o b e
  | some (.pole b) => treeEmbed h hu hw o ((Letter.pole b).value (Fan.count (Arm d) r) κ)

def observeAt (r : ℕ) (κ : ℝ) (C : Point N → Option Letter) (o : Point N) :=
  silent (Fan.count (Arm d) r) κ (C o)

def physicalLetters (κ : ℝ) (C : Point N → Option Letter) (o : Point N) :=
  physicalLetter h hu hw o κ (C o)

theorem reports_letters (κ : ℝ) (C : Point N → Option Letter) :
    Reports h hu hw (physicalLetters h hu hw κ C) (observeAt r κ C) where
  place o := by
    rw [physicalLetters]
    cases C o with
    | none => exact Based.one
    | some p =>
      cases p with
      | hop b e =>
        rw [physicalLetter,← Complex.coe_smul]
        exact (bare_based h hu hw o b e).coeff _
      | pole b => exact tree_based h hu hw (mem_singleton_self o) _
  action o := by
    rw [physicalLetters,observeAt]
    cases C o with
    | none =>
      rw [silent,one_at,map_one]
      exact (building h hu hw N).moves_one
    | some p =>
      cases p with
      | hop b e => exact bare_action h hu hw o κ b e
      | pole b => exact tree_action h hu hw o _

def wordInsertion (κ : ℝ) (C : Point N → Option Letter) :=
  (reports_letters h hu hw κ C).collect univ

theorem word_blank (κ : ℝ) :
    wordInsertion h hu hw κ (noneAt N) = 1 := by
  have ha := reports_letters h hu hw κ (noneAt N)
  exact noncommProd_induction univ (physicalLetters h hu hw κ (noneAt N))
    (fun _ _ _ _ hp => ha.apart hp) (fun x => x = 1)
    (fun _ _ h k => by rw [h,k,Matrix.one_mul]) rfl (fun _ _ => rfl)

omit [NeZero r] in
theorem all_letters (s : ℕ) [NeZero s] (κ : ℝ) (C : Point N → Option Letter) :
    selectedBoard s univ (observeAt r κ C) = observe s r κ C := by
  funext j
  rcases j with o|⟨o,i⟩ <;> simp [selectedBoard,observeAt,observe]

omit [NeZero r] in
theorem all_lenses (s : ℕ) [NeZero s] (κ : ℝ) (θ : BlockId s r N → ℂ) :
    selectedBoard s univ (meterAt r κ (θ ∘ spineId s r)) =
      (fun j => reader κ j (θ j)) := by
  funext j
  rcases j with o|⟨o,i⟩ <;> simp [selectedBoard,meterAt,reader,spineId]

end Atlas

end Exciton
