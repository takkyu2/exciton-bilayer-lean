module

public import Exciton.Endpoint
public import Exciton.TransferGap

/-! The new interval of physical chemical potentials in the full Fock space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology Orbital Weak Torus Torus.Plateau
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    {g : Net X E} {d : Pairing X} {u : Tilt} {K : Op (Mode X)}
    {β U : ℝ} {m n r : ℕ} {W : Matrix (Fock X) (Space X) ℂ}

variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h : ℝ}
 {μ : ℝ}

theorem array_slow (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)]
    (hi : Fintype.card ι ≤ 3) (hh : |h| ≤ U/1000000000000000) (hp : 0 < U) (hu : U ≤ scale) :
    Slow (array a p q N h) (links a ha N) U := by
  refine ⟨fun x => (atEnds_grid _ _ x).trans (by omega),?_,hp,hu⟩
  intro i h'
  rw [weak_value a ha h h']
  exact hh

theorem swing_psd (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ U/1000000000000000) (hp : 0 < U) (hu : U ≤ scale)
    (hm : |μ| ≤ 3*U/8) :
    (lifted (array a p q N h) U (filling p N) (edgeField p q * (U/64) + (U/2+μ))
      (edgeField p q * (U/64) - (U/2+μ)) -
      groundEnergy (array a p q N h) (filling p N) U 0 0 • (1:Mat _)).PosSemidef := by
  let d := (pairing a ha N).pairs
  have hs := array_slow a ha N hi hh hp hu
  have hg : Proper (array a p q N h) :=
    proper (fun i => (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))) _
  have hc : bottom (chemical_hermitian (model_adj d (array a p q N h) (links a ha N) U 0 0)
      d (swing d U μ)).neg =
      groundEnergy (array a p q N h) (filling p N) U 0 0 - offset d := by
    apply hs.endpoint d hm
    intro u hw
    have h₁ : |h| ≤ scale := by linarith
    have h₂ : |U| ≤ scale := by rwa [abs_of_pos hp]
    have hK := chemical_hermitian (model_adj d (array a p q N h) (links a ha N) U 0 0) d u
    exact (eq_sub_iff_add_eq.mpr (chem_minimum a hpq ha hn hi h₁ h₂ hw hK).symm)
  obtain ⟨W,hW⟩ := rotation d
  have ht := lifted_through hW hg (swing d U μ) U
  have f₁ : Orbital.potential d + swing d U μ false = edgeField p q * (U/64) + (U/2+μ) := by
    simp [swing,d,field_eq]; ring
  have f₂ : Orbital.potential d + swing d U μ true = edgeField p q * (U/64) - (U/2+μ) := by
    simp [swing,d,field_eq]; ring
  rw [f₁,f₂] at ht
  unfold d at ht
  rw [← actual_center,head_eq a hpq ha N] at ht
  have ht' := pulled_psd (k := (chemical_hermitian
    (model_adj d (array a p q N h) (links a ha N) U 0 0) d (swing d U μ)).neg) hW ht
  rw [hc,sub_smul] at ht'
  rwa [sub_sub_sub_cancel_right] at ht'

end Exciton.Cold
