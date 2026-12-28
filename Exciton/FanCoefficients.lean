module

public import Exciton.FanSlice
public import Exciton.CoupledExternal

/-! Uniform weights of inserted excitons and of external single and double contacts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}

open Coupled Filter Topology
variable {b₀ b₁ H₀ H₁ F ε : ℝ} {ht : 0 < t} {hu : 0 < U}

def transverse (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U) (b F : ℝ) :=
  Coupled.factor (count A r) (Coupled.center b U (D.coreRate s r ht hu) F)

def Coefficients (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U) (b F : ℝ) :=
  let κ := D.transverse s r ht hu b F
  let T := (D.tree s r).connected ht hu
  let hw := majority_wins (Shaft A s r) (Bud A r)
  let price := fun C => coupling b U (D.rateAt s r ht hu C) κ
  (∀ x ∈ majority (Shaft A s r) (Bud A r),
    1/(40*s) ≤ (port T hw x).re/κ ∧ (port T hw x).re/κ ≤ 12/(5*s)) ∧
  ∀ i j : A, let x := endSite s r i
             let y := endSite s r j
             ∀ C, C = Matrix.single x y 1 ∨ C = doubleTip x y →
               b/(1024*s) ≤ price C ∧ price C ≤ 1024*b/s

theorem coefficients (he : D.Exchange s r ht hu) (hp : D.Ports s r ht hu)
    (hk : Coupled.Range s b₀ b₁ H₀ H₁ b F) :
    D.Coefficients s r ht hu b F := by
  have hw := (D.core_bounds he).window hk
  have hs := (D.core_bounds he).period
  constructor
  · intro x hx
    have hh := hp x hx
    apply hw.zone.port_scale hs
    · rw [count_real]
      exact hh.1
    rw [count_real]
    exact hh.2
  intro i j x y C hc
  have hh := he.2.2 i j
  apply hw.zone.external_scale (hk.cold.trans_le hk.low) hs
  · rw [D.scale_eq]
    rcases hc with rfl|rfl
    · exact hh.1
    exact le_trans (by gcongr; linarith : (1:ℝ)/(256*s) ≤ 1/(128*s)) hh.2.2.1
  rw [D.scale_eq]
  rcases hc with rfl|rfl
  · exact hh.2.1.trans (by gcongr; norm_num)
  exact hh.2.2.2

end Fan

end Grove

end Exciton
