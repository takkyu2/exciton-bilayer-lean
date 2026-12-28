module

public import Exciton.StrandScale

/-! Local driver norm and unshifted cell trace depend only on the cell parameters. -/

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

def heatSize (a F : ℝ) (o : Point N) :=
  let H := drivenHeat h hu hw a F
  ‖H (spineId s r o)‖ + ∑ i, ‖H (bankId o i)‖

abbrev unitBox (d : Bool) : Axis d → ℕ := fun _ => 1

omit [∀ i, NeZero (N i)] in
theorem heat_same (a F : ℝ) (o : Point N) :
    heatSize h hu hw a F o = heatSize h hu hw a F (0 : Point (unitBox d)) := rfl

omit [∀ i, NeZero (N i)] in
theorem trace_same (a F : ℝ) (o : Point N) :
    cellTrace (drivenHeat h hu hw a F) o =
      cellTrace (drivenHeat h hu hw a F) (0 : Point (unitBox d)) := rfl

omit [∀ i, NeZero (N i)] in
theorem continuous_heat (i : BlockId s r N) :
    Continuous (fun p : ℝ × ℝ => drivenHeat h hu hw p.1 p.2 i) := by
  have he (t : ℂ) : Desk.field (loadAt i) t = t • diagonal (fun x => (loadAt i x:ℂ)) := by
    ext x y
    simp [Desk.field,diagonal_apply]
  simp only [drivenHeat,driver,he]
  fun_prop

omit [∀ i, NeZero (N i)] in
theorem continuous_size (o : Point N) :
    Continuous (fun p : ℝ × ℝ => heatSize h hu hw p.1 p.2 o) :=
  (continuous_heat h hu hw (spineId s r o)).norm.add
    (continuous_finsetSum _ fun i _ => (continuous_heat h hu hw (bankId o i)).norm)

omit [∀ i, NeZero (N i)] in
theorem continuous_cell (o : Point N) :
    Continuous (fun p : ℝ × ℝ => cellTrace (drivenHeat h hu hw p.1 p.2) o) := by
  have hi (i : BlockId s r N) : Continuous (fun p : ℝ × ℝ =>
      (exp (drivenHeat h hu hw p.1 p.2 i)).trace) :=
    (mexp_cont.comp (continuous_heat h hu hw i)).matrix_trace
  exact (hi (spineId s r o)).mul (continuous_finsetProd _ fun i _ => hi (bankId o i))

theorem compact_cell (d : Bool) {a₀ a₁ T : ℝ} (ha : 0 < a₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {N : Axis d → ℕ} [∀ i, NeZero (N i)] (o : Point N)
      (a F : ℝ), a ∈ Set.Icc a₀ a₁ → F ∈ Set.Icc 0 T →
      heatSize h hu hw a F o ≤ L ∧ L⁻¹ ≤ ‖cellTrace (drivenHeat h hu hw a F) o‖ := by
  let o : Point (unitBox d) := 0
  let A := Set.Icc a₀ a₁ ×ˢ Set.Icc 0 T
  let X (p : ℝ × ℝ) := heatSize h hu hw p.1 p.2 o
  let Y (p : ℝ × ℝ) := ‖cellTrace (drivenHeat h hu hw p.1 p.2) o‖
  have hx : Continuous X := continuous_size h hu hw o
  have hy : Continuous Y := (continuous_cell h hu hw o).norm
  have hh (p : ℝ × ℝ) (hp : p ∈ A) : 0 < Y p :=
    norm_pos_iff.mpr (alive_cell h hu hw (ha.trans_le hp.1.1) p.2 o)
  have hc : IsCompact A := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,hL⟩ := (hc.image_of_continuousOn
    (hx.continuousOn.add (hy.continuousOn.inv₀ fun p hp => (hh p hp).ne'))).bddAbove
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro N inst i a F h₁ h₂
  rw [heat_same,trace_same]
  have hp : (a,F) ∈ A := ⟨h₁,h₂⟩
  have hb : X (a,F) + (Y (a,F))⁻¹ ≤ max 1 L :=
    (hL (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)
  have hy' := hh (a,F) hp
  constructor
  · exact (le_add_of_nonneg_right (by positivity)).trans hb
  rw [inv_le_comm₀ (by positivity) hy']
  exact (le_add_of_nonneg_left (show 0 ≤ X (a,F) by unfold X heatSize; positivity)).trans hb

end Atlas

end Exciton
