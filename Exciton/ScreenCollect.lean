module

public import Exciton.ScreenLens

/-! Products of independent measurements on arbitrary sets of cells. -/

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

namespace Reports
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (hA : Reports h hu hw A Y)

theorem product (hA : Reports h hu hw A Y) (hB : Reports h hu hw B W) :
    Reports h hu hw (fun o => A o * B o) (fun o => Y o * W o) where
  place o := (hA.place o).times (hB.place o)
  action o := by
    let i := spineId s r o
    change (building h hu hw N).MovesAs _ ((Desk.pull (basis h hu hw N)).symm (inclusion Register i (Y o * W o)))
    rw [map_mul (inclusion Register i),map_mul]
    exact (hA.action o).times (hB.action o)

include hA

theorem apart (ho : o ≠ o') : Commute (A o) (A o') := by
  apply (hA.place o).commute (hA.place o')
  simp [Finset.disjoint_left]
  grind

def collect (Q : Finset (Point N)) :=
  Q.noncommProd A (fun _ _ _ _ h => hA.apart h)

@[simp] theorem collect_empty : hA.collect ∅ = 1 := noncommProd_empty _ _

theorem collect_insert (ho : o ∉ Q) : hA.collect (insert o Q) = A o * hA.collect Q :=
  noncommProd_insert_of_notMem _ _ _ _ ho

theorem collect_based (Q : Finset (Point N)) :
    Based (building h hu hw N).label (fullCells s r Q) (hA.collect Q) := by
  refine noncommProd_induction Q _ _ _ (fun _ _ => Based.times) .one fun o ho =>
    (hA.place o).mono ?_
  simp only [Finset.subset_iff,on_board,mem_singleton]
  exact fun _ he => he.symm ▸ ho

theorem collect_real (ha : ∀ o, (A o).IsHermitian) (Q : Finset (Point N)) :
    (hA.collect Q).IsHermitian := by
  induction Q using Finset.induction_on with
  | empty => rw [collect_empty]; exact isHermitian_one
  | @insert o Q ho ih =>
    have hc : Commute (A o) (hA.collect Q) :=
      noncommProd_induction Q _ _ (Commute (A o)) (fun _ _ h k => h.mul_right k)
        (.one_right _) (fun _ h => hA.apart (ne_of_mem_of_not_mem h ho).symm)
    rw [collect_insert hA ho,IsHermitian,conjTranspose_mul,ih.eq,(ha _).eq,hc.eq]

theorem collect_union (hd : Disjoint Q Q') :
    hA.collect (Q ∪ Q') = hA.collect Q * hA.collect Q' := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert o Q ho ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_left.mp hd
    rw [insert_union,collect_insert hA (by simp [ho,ha]),collect_insert hA ho,
      ih hb,Matrix.mul_assoc]

end Reports

end Atlas

end Exciton
