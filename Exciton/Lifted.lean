module

public import Exciton.Chemical
public import Exciton.Vectorize

/-! Pulling the two tilted molecular number operators back to the original physical layers. -/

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

def tiltCost (m n r : ℕ) (a b : ℝ) : ℝ := a * ((n:ℝ)-m) + b * ((r:ℝ)-m)

def layerBias (X : Type) [DecidableEq X] (m : ℕ) (a b : ℝ) : Mat (Fock X) :=
  diagonal fun i => (tiltCost m i.1.card i.2.card a b : ℂ)

def lifted (g : Net X E) (U : ℝ) (m : ℕ) (a b : ℝ) :=
  full g U 0 0 - layerBias X m a b

theorem bias_through (hw : Rotation d W) (u : Tilt) :
    Through W (layerBias X (headCount d) (Orbital.potential d + u false) (Orbital.potential d + u true) +
      offset d • (1:Mat (Fock X)))
      (Orbital.potential d • (countOp d false + countOp d true) -
        (2 * (refEnergy d:ℂ)) • 1 + source d (atReal u)) := by
  rw [Through,layerBias,source,count_diag,count_diag,Matrix.add_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_add,Matrix.mul_one]
  ext i j
  simp only [diagonal_mul,mul_diagonal,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Complex.real_smul]
  by_cases hz : W i j = 0
  · simp [hz]
  have h₁ : (i.1.card:ℂ) = headCount d + ((qsum d j).1:ℂ) := by
    exact_mod_cast hw.support hz false
  have h₂ : (i.2.card:ℂ) = headCount d + ((qsum d j).2:ℂ) := by
    exact_mod_cast hw.support hz true
  simp only [offset,tiltCost,couple,atReal,Orbital.read,Bool.false_eq_true,ite_false,ite_true]
  push_cast
  rw [h₁,h₂]
  ring

theorem lifted_through (hw : Rotation d W) (hg : Proper g) (u : Tilt) (U : ℝ) :
    Through W (lifted g U (headCount d) (Orbital.potential d + u false) (Orbital.potential d + u true) -
      offset d • (1:Mat (Fock X))) (-chemical d (centered d g U 0 0) u) := by
  have ht := ((hw.total hg U 0 0).add (bias_through hw u)).neg
  unfold lifted chemical centered
  convert ht using 1
  · abel
  · abel

theorem pulled_psd (hw : Rotation d W) {A : Mat (Fock X)} {k : K.IsHermitian}
    (ht : Through W A K) :
    (A - bottom k • (1:Mat (Fock X))).PosSemidef := by
  have hp := (Magnet.lowest_psd k).mul_mul_conjTranspose_same W
  rwa [Matrix.mul_sub,← ht,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_assoc,hw.right,mul_one,Matrix.smul_mul,hw.right] at hp
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h : ℝ}

def edgeField (p q : ℕ) : ℝ := if 2*p < q then -1 else 1

theorem field_eq (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    Orbital.potential (pairing a ha N).pairs = edgeField p q := by
  simp [Orbital.potential,edgeField,pairing,Matching.pairs]

theorem array_psd (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    (hw : ∀ b, |u b| ≤ 98/100) :
    (lifted (array a p q N h) U (filling p N) (edgeField p q + u false) (edgeField p q + u true) -
      groundEnergy (array a p q N h) (filling p N) U 0 0 • (1:Mat _)).PosSemidef := by
  let d := (pairing a ha N).pairs
  have hk : (bare a ha N h U).IsHermitian := model_adj _ _ _ _ _ _
  have hg : Proper (array a p q N h) :=
    proper (fun i => (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))) _
  obtain ⟨W,hW⟩ := rotation d
  have hc := chemical_hermitian hk d u
  have ht := lifted_through hW hg u U
  unfold d at ht
  rw [← actual_center,head_eq a hpq ha N,field_eq] at ht
  have hp := pulled_psd (k := hc.neg) hW ht
  rw [groundEnergy,chem_minimum a hpq ha hn hi hh hu hw hc,add_comm (bottom _) (offset _),add_smul,← sub_sub]
  exact hp

end Exciton.Cold
