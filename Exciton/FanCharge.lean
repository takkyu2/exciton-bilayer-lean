module

public import Exciton.FanInterval
public import Exciton.ReservoirPeriod

/-! A real field satisfying the cell number condition while retaining all local angular estimates. -/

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

variable {T : Type} [Fintype T] {X E : T → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (E i)]
    {V ω δ η c K L : ℝ} (α β : ∀ i, E i → X i)
open Reservoir

def Matched (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U)
    (b F V η c ε : ℝ) :=
  let g := strength b U (D.coreRate s r ht hu)
  let W := tower (count A r) g
  let f := components α β b
  expected W f (b*F) = η*V/2 ∧
  Period W f (b*F) c ε ∧ D.Field s r ht hu b F ε ∧ D.Coefficients s r ht hu b F

def Fits (n : ℕ) (K L b₀ b₁ S ω c ε : ℝ) :=
  ∀ {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ} {b V g v d : ℝ},
    Cell (tower n g) f q b b₁ n V ω K L →
    Window n v g (b₀*S/1352) (32*b₁*S) d → |2*g*v| ≤ b₁*hot ω →
    Period (tower n g) f (2*g*v) c ε

theorem match_field (hp : D.Prepared s r ht hu b₀ b₁ (Reservoir.cold b₁ K L δ) (hot ω) ε)
    (hr : Fits (count A r) K L b₀ b₁ s ω c ε) (hs : 1352*hot ω ≤ s)
    (hb : 1 ≤ b₀) (hm : b ∈ Set.Icc b₀ b₁) (hg : Geometry X E (count A r) V ω K L)
    (hd : 0 < δ) (ht' : δ ≤ η) (he : η ≤ 1-2*ω) :
    ∃ F ∈ Set.Icc (Reservoir.cold b₁ K L δ) (hot ω), D.Matched α β s r ht hu b F V η c ε := by
  let g := strength b U (D.coreRate s r ht hu)
  have h := hg.realize α β (hb.trans hm.1) hm.2 g
  obtain ⟨F,hF,hμ,_⟩ := h.field_exists hd ht' he
  have hk : Coupled.Range s b₀ b₁ (Reservoir.cold b₁ K L δ) (hot ω) b F :=
    ⟨zero_lt_one.trans_le hb,hm.1,hm.2,h.cold_pos hd,hF.1,hF.2,hs⟩
  have hw := (D.core_bounds hp.2.1).window hk
  refine ⟨F,hF,hμ,?_,hp.2.2.2 b F hk⟩
  have he := located (F:=F) hw.g_pos
  have hx : |b*F| ≤ b₁ * hot ω := by
    have hf := (h.cold_pos hd).trans_le hF.1
    rw [abs_of_pos (mul_pos h.b_pos hf)]
    exact mul_le_mul hm.2 hF.2 hf.le h.B_pos.le
  have hh := hr h hw (by rw [he]; exact hx)
  rwa [he] at hh

end Fan

end Grove

end Exciton
