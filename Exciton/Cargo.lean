module

public import Exciton.PassageBound
public import Exciton.ExteriorUnits

/-! Time and norm budgets on finite ordered expansions with a second Hilbert space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Filter Topology Passage
open scoped Kronecker
variable {T ι Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    {j : Z → T} {d : ℕ} {H : ι → Mat (Fock Z)} {t p q u C : ℝ}
    {A B : ι → Mat (Fock Z × Y)}

abbrev Parcel (Z : Type) := ℝ × Mat (Fock Z) × ℝ

def admissible (j : Z → T) (d : ℕ) (l : List (Parcel Z)) :=
  ∀ a ∈ l, 0 ≤ a.1 ∧ Priced j d a.2.1 a.2.2

def elapsed (l : List (Parcel Z)) := (l.map Prod.fst).sum
def invoice (l : List (Parcel Z)) := (l.map fun a => a.2.2).prod

def history (H : ι → Mat (Fock Z)) (l : List (Parcel Z)) (W : Mat Y) (i : ι) :=
  chain l Prod.fst (fun a => a.2.1) (H i) ⊗ₖ W

/-- The bound is tested on whole families, with one functional for all choices of the contact set. -/
def fares (j : Z → T) (d : ℕ) (H : ι → Mat (Fock Z)) (t C : ℝ)
    (L : (ι → Mat (Fock Z × Y)) →ₗ[ℂ] ℂ) :=
  ∀ (l : List (Parcel Z)) (W : Mat Y), admissible j d l → elapsed l = t →
    ‖L (history H l W)‖ ≤ C * (invoice l * ‖W‖)

/-- Retaining every bounded linear test also permits passage to product limits. -/
def Dressed (j : Z → T) (d : ℕ) (H : ι → Mat (Fock Z)) (t p : ℝ)
    (A : ι → Mat (Fock Z × Y)) :=
  0 ≤ p ∧ ∀ (L : (ι → Mat (Fock Z × Y)) →ₗ[ℂ] ℂ) (C : ℝ),
    0 ≤ C → fares j d H t C L → ‖L A‖ ≤ C*p

theorem admissible.cost {l : List (Parcel Z)} (h : admissible j d l) : 0 ≤ invoice l :=
  ticket_nonneg (l:=l) (j:=j) (d:=d) (Y:=fun a : Parcel Z => a.2.1) (p:=fun a : Parcel Z => a.2.2)
    (fun a ha => (h a ha).2)

namespace Dressed

theorem word {l : List (Parcel Z)} (h : admissible j d l) (W : Mat Y) :
    Dressed j d H (elapsed l) (invoice l * ‖W‖) (history H l W) :=
  ⟨mul_nonneg h.cost (norm_nonneg _),fun _ _ _ hl => hl l W h rfl⟩

theorem raise (h : Dressed j d H t p A) (hp : p ≤ q) : Dressed j d H t q A :=
  ⟨h.1.trans hp,fun L C hc hl => (h.2 L C hc hl).trans (mul_le_mul_of_nonneg_left hp hc)⟩

theorem add (h : Dressed j d H t p A) (k : Dressed j d H t q B) :
    Dressed j d H t (p+q) (A+B) := by
  refine ⟨add_nonneg h.1 k.1,fun L C hc hl => ?_⟩
  rw [map_add,mul_add]
  exact (norm_add_le ..).trans (add_le_add (h.2 L C hc hl) (k.2 L C hc hl))

theorem coeff (h : Dressed j d H t p A) (z : ℂ) : Dressed j d H t (‖z‖*p) (z • A) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,fun L C hc hl => ?_⟩
  rw [map_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.2 L C hc hl) (norm_nonneg _)

theorem real (h : Dressed j d H t p A) (z : ℝ) : Dressed j d H t (|z| * p) (z • A) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.coe_smul] using h.coeff z

theorem closed [Fintype ι] {f : ℕ → ι → Mat (Fock Z × Y)} (hf : Tendsto f atTop (𝓝 A))
    (h : ∀ᶠ n in atTop, Dressed j d H t p (f n)) : Dressed j d H t p A := by
  obtain ⟨n,hn⟩ := h.exists
  refine ⟨hn.1,fun L C hc hl => ?_⟩
  apply le_of_tendsto ((L.continuous_of_finiteDimensional.tendsto A).comp hf).norm
  exact h.mono fun i hi => hi.2 L C hc hl

end Dressed

end Embed.Layout

end Exciton
