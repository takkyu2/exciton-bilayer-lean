module

public import Exciton.EchoMotion
public import Exciton.Metric

/-! The graph metric and summation of the geometric decay by the local degree bound. -/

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

theorem walk_length {n : ℕ} (ht : Walk (grid (fun _ => 0)) n i j) :
    distance i j ≤ n := by
  simpa only [distance_same,zero_add] using
    ht.lip (distance i) (fun e => distance_step i e.1 e.2)

theorem distance_rev (i j : Point N) : distance i j = distance j i :=
  le_antisymm (walk_length (shortest _ j i).rev) (walk_length (shortest _ i j).rev)

theorem distance_join (i j o : Point N) :
    distance i o ≤ distance i j + distance j o :=
  walk_length ((shortest _ i j).join (shortest _ j o))

omit [∀ i, NeZero (N i)] in
theorem in_adjacent (ht : nextTo (grid (fun _ => 0)) i j) : j ∈ adjacent i := by
  obtain ⟨⟨o,a⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ht
  · exact mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,by simp [grid,Torus.tip]⟩)

def damp (i j : Point N) := (1/8:ℝ)^distance i j

omit [∀ i, NeZero (N i)] in
theorem damp_nn (i j : Point N) : 0 ≤ damp i j := by unfold damp; positivity

theorem damp_path {n : ℕ} (ht : Walk (grid (fun _ => 0)) n i j) :
    (1/8:ℝ)^n ≤ (if i = j then 1 else 0) + (1/8)*∑ z ∈ adjacent i, damp z j := by
  have hp (k : Point N) : 0 ≤ ∑ z ∈ adjacent k, damp z j :=
    sum_nonneg fun _ _ => damp_nn _ _
  cases ht with
  | stay =>
    rw [ite_eq_left rfl]
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hp _)))
  | @step k i z j he ht =>
    rw [pow_succ']
    refine le_add_of_nonneg_of_le (by split <;> norm_num)
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
      (walk_length ht)).trans (single_le_sum (f:=fun z => damp z j)
        (fun _ _ => damp_nn _ _) (in_adjacent he))

theorem damp_sum (i : Point N) : ∑ j, damp i j ≤ 4 := by
  obtain ⟨o,_,ho⟩ := exists_max_image univ (fun k : Point N => ∑ j, damp k j)
    ⟨i,mem_univ _⟩
  refine (ho i (mem_univ _)).trans ?_
  have hh := sum_le_sum (s:=univ) fun j _ => damp_path (shortest (fun _ => 0) o j)
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=univ) (t:=adjacent o)] at hh
  simp only [sum_ite_eq,mem_univ,ite_true] at hh
  have hc : ((adjacent o).card:ℝ) ≤ 6 := by exact_mod_cast adjacent_card o
  have hm := (sum_le_sum (s:=adjacent o) fun z _ => ho z (mem_univ _))
  rw [sum_const,nsmul_eq_mul] at hm
  have ht := mul_le_mul_of_nonneg_right hc (show 0 ≤ ∑ j, damp o j from
    sum_nonneg fun _ _ => damp_nn _ _)
  unfold damp at *
  linarith

end Tide

end Atlas

end Exciton
