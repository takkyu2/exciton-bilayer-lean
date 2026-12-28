module

public import Exciton.EncloseWall

/-! Each individual mixed trace preserves the prescribed charge sector after the exterior penalty. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)

open Defect Coupled
variable {m k : ℕ} {ν : ℝ} {A : Mat (Fock Z)}

omit [Fintype T] in
theorem residue_keep (m : ℕ) (s r : Finset T) (β : ℝ) :
    Commute (sectionAt Z m m) (D.residueAt β s r) := by
  rw [section_equal]
  have hh (a : T) : Commute (D.A a) (numberBlock Z m) := keep_piece m (D.piece a).p _ _
  have he (a : T) : Commute (numberBlock Z m) (D.P a) :=
    ((D.base a).well.projection_commutes (hh a)).symm
  refine Commute.mul_right ?_ (D.force_comm fun a _ => he a)
  refine noncommProd_induction r _ _ (Commute (numberBlock Z m))
    (fun _ _ => Commute.mul_right) (.one_right _) fun a _ => ?_
  exact ((hh a).symm.smul_right (-β)).exp_right.sub_right (he a)

omit [Fintype ι] [DecidableEq ι] in
theorem gain_sector (G : Links T ι) (hv : ∀ i, Commute (V i) (numberBlock Z m))
    (x : ℝ) (F : Finset ι) : Commute (D.gain G V x F) (sectionAt Z m m) := by
  rw [section_equal]
  exact (Commute.sum_left _ _ _ fun i _ => D.keep_second G m hv i).smul_left _

omit [Fintype ι] in
theorem core_sector (G : Links T ι) (hv : ∀ i, Commute (V i) (numberBlock Z m))
    (F I : Finset ι) (β t : ℝ) :
    Commute (D.contactCore G V F I β t) (sectionAt Z m m) := by
  refine Commute.add_left ?_ (D.gain_sector G hv _ _)
  rw [section_equal]
  exact ((Commute.sum_left _ _ _ fun a _ => keep_piece m (D.piece a).p _ _).add_left
    ((Commute.sum_left _ _ _ fun i _ => hv i).smul_left t)).smul_left _

theorem canonical_wall (G : Links T ι) (hv : ∀ i, Commute (V i) (numberBlock Z m))
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hν : 0 ≤ ν)
    (β t : ℝ) (s : Finset T) (F : Finset ι) (r : Finset T) (N : Mat (Fock Z)) :
    D.markedSample G V β t F r (D.gain G V (β*t^2) Fᶜ) (N*sectionAt Z m m) =
      D.markedSample G V β t F r (D.gain G V (β*t^2) Fᶜ + D.flatWall s m k ν)
        (N*sectionAt Z m m) := by
  refine Expansion.mixed_congr fun I _ => ?_
  let X := D.contactCore G V F I β t + D.gain G V (β*t^2) Fᶜ
  have hc : Commute X (sectionAt Z m m) :=
    (D.core_sector G hv F I β t).add_left (D.gain_sector G hv _ _)
  have ht : Through (sectionAt Z m m) X (X + D.flatWall s m k ν) := by
    rw [Through,Matrix.mul_add,D.flat_vanish hk hν,add_zero,hc.eq]
  have hu := ht.exp
  rw [Through,hc.exp_left.eq] at hu
  rw [← add_assoc,Matrix.mul_assoc N,(D.residue_keep ..).eq,Matrix.mul_assoc,
    Matrix.mul_assoc,hu,Matrix.mul_assoc N,Matrix.mul_assoc]

end Embed.Layout

end Exciton
