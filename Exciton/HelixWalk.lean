module

public import Exciton.EchoMetric

/-! A geometric range interaction can be paid for by the nearest-neighbor Dirichlet energy. -/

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

def tailEnergy (u : Point N → ℝ) (i : Point N) := ∑ j, damp i j * (u i-u j)^2

theorem split_square (x y z : ℝ) : (x-y)^2 ≤ (5/4)*(z-y)^2 + 5*(x-z)^2 := by
  nlinarith [sq_nonneg ((z-y)-4*(x-z))]

theorem tail_step (u : Point N → ℝ) (i : Point N) :
    tailEnergy u i ≤ (5/32) * ∑ z ∈ adjacent i, tailEnergy u z +
      (5/2)*∑ z ∈ adjacent i, (u i-u z)^2 := by
  have he (j : Point N) :
      damp i j * (u i-u j)^2 ≤
        ∑ z ∈ adjacent i, ((5/32)*(damp z j*(u z-u j)^2) + (5/8)*damp z j*(u i-u z)^2) := by
    have hs := mul_le_mul_of_nonneg_right (damp_path (shortest (fun _ => 0) i j))
      (sq_nonneg (u i-u j))
    change damp i j * _ ≤ _ at hs
    rw [add_mul,show (if i = j then 1 else 0 : ℝ)*(u i-u j)^2 = 0 by split <;> simp_all,
      zero_add,mul_assoc,sum_mul,mul_sum] at hs
    refine hs.trans (sum_le_sum fun z _ => ?_)
    linarith [mul_le_mul_of_nonneg_left (split_square (u i) (u j) (u z)) (damp_nn z j)]
  refine (sum_le_sum (s:=univ) fun j _ => he j).trans ?_
  rw [sum_comm,mul_sum,mul_sum (s:=adjacent i),← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show (5/8:ℝ)*(∑ j, damp z j) ≤ 5/2 by linarith [damp_sum z]) (sq_nonneg _))

theorem neighbor_sum (f : Point N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, ∑ z ∈ adjacent i, f z ≤ 6 * ∑ i, f i := by
  have ht (i : Point N) : ∑ z ∈ adjacent i, f z =
      ∑ z, if i ∈ adjacent z then f z else 0 := by
    rw [← sum_filter]
    congr 1
    ext z
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨Scene.symmetric_adjacent,Scene.symmetric_adjacent⟩
  simp_rw [ht]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  have hs : univ.filter (fun i => i ∈ adjacent j) = adjacent j := by ext; simp
  rw [← sum_filter,hs,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast adjacent_card j) (hf _)

theorem tail_cost (u : Point N → ℝ) :
    ∑ i, tailEnergy u i ≤ 40 * ∑ i, ∑ z ∈ adjacent i, (u i-u z)^2 := by
  have ht := sum_le_sum (s:=univ) fun i _ => tail_step u i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hh := neighbor_sum (tailEnergy u) fun i =>
    sum_nonneg fun j _ => mul_nonneg (damp_nn i j) (sq_nonneg _)
  linarith

end Tide

end Atlas

end Exciton
