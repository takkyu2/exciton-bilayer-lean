module

public import Exciton.HelixFerry

/-! Match the physical gauge charge to the integer level of the two tree registers. -/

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

theorem level_diff {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {L : Finset X}
    (hn : n + Lᶜ.card = L.card) (u v : Magnet.Band L × Magnet.Band L) :
    (Coupled.level ((labels hn).symm v):ℤ) - Coupled.level ((labels hn).symm u) =
      (v.1.val - u.1.val:ℤ) + (v.2.val - u.2.val:ℤ) := by
  obtain ⟨p,rfl⟩ := (labels hn).surjective u
  obtain ⟨q,rfl⟩ := (labels hn).surjective v
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  simp only [Coupled.level,labels,Equiv.prodCongr_apply,Prod.map,number_eq]
  omega

theorem tree_roll (o : Point N) (z : ℂ) (M : Mat (TreeState d r)) :
    roll tally z (treeEmbed h hu hw o M) = treeEmbed h hu hw o (roll Coupled.level z M) := by
  unfold treeEmbed
  refine Helix.join (building h hu hw N) z (treePlace s r o false)
    (treePlace s r o true) (treeIndex h hu hw o) Coupled.level ?_ M
  change ∀ i j, (Coupled.level ((labels (count_width (Arm d) s r)).symm j):ℤ) -
    Coupled.level ((labels (count_width (Arm d) s r)).symm i) = _
  exact level_diff (count_width (Arm d) s r)

theorem lens_roll (o : Point N) (κ : ℝ) (θ z : ℂ) :
    roll tally z (lens h hu hw o κ θ) = lens h hu hw o κ (θ+z) := by
  rw [lens,map_add,Helix.identity,tree_roll,map_sub,Helix.identity,rotor_roll,lens]

theorem collect_lens (κ : ℝ) (θ : Point N → ℂ) (z : ℂ) :
    roll tally z (fullMeter h hu hw κ θ) = fullMeter h hu hw κ (fun o => θ o + z) := by
  have he (Q : Finset (Point N)) :
      roll tally z ((reports_lens h hu hw κ θ).collect Q) =
        (reports_lens h hu hw κ (fun o => θ o + z)).collect Q := by
    induction Q using Finset.induction_on with
    | empty => simp [Reports.collect_empty,Helix.identity]
    | @insert i Q hi ih =>
      have ha := congrArg (roll tally z) ((reports_lens h hu hw κ θ).collect_insert hi)
      refine ha.trans (Eq.trans ?_ ((reports_lens h hu hw κ (fun o => θ o + z)).collect_insert hi).symm)
      rw [Helix.product,ih]
      exact congrArg (· * _) (lens_roll (h:=h) (hu:=hu) (hw:=hw) i κ (θ i) z)
  exact he univ

end Tide

end Atlas

end Exciton
