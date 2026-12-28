module

public import Exciton.CoastRegisters
public import Exciton.ScreenReal

/-! On complete cells the exterior number source gives the usual local product tags. -/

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

theorem partial_tag (Q : Finset (Point N)) (t : ℂ) :
    exp (Desk.pull (basis h hu hw N) ((building h hu hw N).spinSource
      (fullCells s r Q) (t*Complex.I))) =
    Partitioned.slice (registers s r Q) (numberTag loadAt t) := by
  let b := registers s r Q
  let f (i : BlockId s r N) (x : Register i) := if i ∈ b then loadAt i x else 0
  have ht (i : BlockId s r N) : (if i ∈ b then numberTag loadAt t i else 1) =
      numberTag f t i := by
    by_cases hi : i ∈ b
    · simp [f,numberTag,hi]
    simp [f,numberTag,hi]
  have hu' : Partitioned.slice b (numberTag loadAt t) = tensor (numberTag f t) := by
    unfold Partitioned.slice
    exact congrArg tensor (funext ht)
  rw [hu',← Desk.pull_exp,spinSource,Desk.field,Cold.exp_entries]
  unfold numberTag
  rw [tensor_diag]
  ext σ τ
  simp only [Desk.pull_apply,diagonal_apply,Equiv.apply_eq_iff_eq]
  split
  · rw [partial_charge,← Complex.exp_sum,← sum_mul,← sum_mul,← Complex.ofReal_sum]
    have hh : ∑ i, f i (σ i) = ∑ i ∈ b, loadAt i (σ i) := by
      unfold f; rw [← sum_filter]; simp
    rw [hh]
    congr 1
    unfold b
    ring
  rfl

theorem mixed_source_heat (Q : Finset (Point N)) {t z z' : ℂ} (ht : z+z' = t*Complex.I) :
    let D := building h hu hw N
    let S := fullCells s r Q
    exp (D.mixedSource (basis h hu hw N) S z z') =
      exp (D.subSource S z z') ⊗ₖ Partitioned.slice (registers s r Qᶜ) (numberTag loadAt t) := by
  intro D S
  have hs : fullCells s r Qᶜ = Sᶜ := by ext; simp [S]
  let e := basis h hu hw N
  let M := D.subSource S z z'
  let P := Desk.pull e (D.spinSource (fullCells s r Qᶜ) (t*Complex.I))
  have he : D.mixedSource e S z z' = innerCopy (Board s r N) M + outerCopy (Fock (Sites s r N)) P := by
    have hh := D.spin_source_union (s:=S) (s':=Sᶜ) disjoint_compl_right (z+z')
    rw [union_compl,← hs,ht] at hh
    unfold mixedSource sourceChange M P
    rw [ht,hh,map_add,map_add]
    abel
  rw [he,Matrix.exp_add_of_commute _ _ (cross_legs M P).symm,← first_exp,← spin_heat,
    ← partial_tag h hu hw]
  change (exp M ⊗ₖ (1:Mat (Board s r N))) * ((1:Mat (Fock (Sites s r N))) ⊗ₖ exp P) = _
  rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

end Atlas

end Exciton
