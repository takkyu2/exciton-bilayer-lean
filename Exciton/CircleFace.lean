module

public import Exciton.Circle
public import Exciton.LocatorRange
public import Exciton.ChorusAll

/-! Collect the individual contacts in a positive coupling for each lattice direction. -/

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

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {ξ χ : Point N → ℝ}

def faceTotal (a κ : ℝ) (i : Axis d) :=
  ∑ q : Reach d, if q.val.1 = i then strengthAt h hu hw a κ q else 0

theorem merge_faces (a κ : ℝ) (f : Axis d → ℝ) :
    ∑ i, faceTotal h hu hw a κ i * f i =
      ∑ q : Reach d, strengthAt h hu hw a κ q * f q.val.1 := by
  simp only [faceTotal,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem face_total_bounds (hf : (motif d).Coefficients s r hw hu a F) (ha : 0 ≤ a)
    (i : Axis d) :
    let k := (motif d).transverse s r hw hu a F
    a/(1024*s) ≤ faceTotal h hu hw a k i ∧ faceTotal h hu hw a k i ≤ 12*(1024*a/s) := by
  let k := (motif d).transverse s r hw hu a F
  let f (q : Reach d) := if q.val.1 = i then strengthAt h hu hw a k q else 0
  change a/(1024*s) ≤ ∑ q, f q ∧ ∑ q, f q ≤ _
  constructor
  · let q₀ : Reach d := ⟨(i,true,if i.val = .y then false else true),by
      by_cases hi : i.val = .y <;> simp [acrossFace,hi]⟩
    have hb : a/(1024*s) ≤ f q₀ := by
      rw [show f q₀ = strengthAt h hu hw a k q₀ from ite_eq_left rfl]
      exact (per_face h hu hw hf q₀).1
    refine hb.trans (single_le_sum (f:=f) (fun q _ => ?_) (mem_univ q₀))
    unfold f
    split
    · exact (show (0:ℝ) ≤ a/(1024*s) by positivity).trans (per_face h hu hw hf q).1
    exact le_rfl
  calc
    ∑ q, f q ≤ ∑ _ : Reach d, 1024*a/s := by
      refine sum_le_sum fun q _ => ?_
      unfold f
      split
      · exact (per_face h hu hw hf q).2
      positivity
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast reach_count d) (by positivity)

end Atlas

end Exciton
