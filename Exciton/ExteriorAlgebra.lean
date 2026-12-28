module

public import Exciton.EnclosePhysical
public import Exciton.DeskSector

/-! The algebra retaining the microscopic marked region and representing the exterior on a full spin basis. -/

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
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}

theorem moves_one : D.MovesAs 1 1 :=
  D.movesAs_iff.mpr fun _ _ => .one

variable {D}
theorem MovesAs.times (h : D.MovesAs M H) (k : D.MovesAs N K) : D.MovesAs (M*N) (H*K) :=
  D.movesAs_iff.mpr fun v x => (D.movesAs_iff.mp h v x).mul (D.movesAs_iff.mp k v x)

theorem MovesAs.complex (h : D.MovesAs M H) (z : ℂ) : D.MovesAs (z • M) (z • H) :=
  D.movesAs_iff.mpr fun v x => (D.movesAs_iff.mp h v x).smul z

variable (D)
inductive Transfer (e : Y ≃ D.Config) (s : Finset T) :
    Mat (Fock Z) → Mat (Fock Z × Y) → Prop
  | split {M N : Mat (Fock Z)} {H : Mat D.Config} (h : Based D.label s M) (k : Based D.label sᶜ N) (l : D.MovesAs N H) :
    Transfer e s (M*N) (M ⊗ₖ Desk.pull e H)
  | add {M N : Mat (Fock Z)} {X Y' : Mat (Fock Z × Y)} (h : Transfer e s M X) (k : Transfer e s N Y') : Transfer e s (M+N) (X+Y')
  | coeff (z : ℂ) {M : Mat (Fock Z)} {X : Mat (Fock Z × Y)} (h : Transfer e s M X) : Transfer e s (z • M) (z • X)

namespace Transfer
variable {D}

theorem inside (e : Y ≃ D.Config) (h : Based D.label s M) : D.Transfer e s M (M ⊗ₖ 1) := by
  simpa only [Matrix.mul_one,map_one] using
    (Transfer.split (e:=e) h Based.one D.moves_one)

theorem outside (e : Y ≃ D.Config) (h : Based D.label sᶜ M) (l : D.MovesAs M H) :
    D.Transfer e s M (1 ⊗ₖ Desk.pull e H) := by
  simpa only [Matrix.one_mul] using (Transfer.split (e:=e) (s:=s) Based.one h l)

theorem initial (e : Y ≃ D.Config) (s : Finset T) : D.Transfer e s 1 1 := by
  simpa only [one_kronecker_one] using (inside (s:=s) e Based.one)

theorem zero (e : Y ≃ D.Config) (s : Finset T) : D.Transfer e s 0 0 := by
  simpa only [zero_kronecker] using (inside (s:=s) e Based.zero)

theorem times (h : D.Transfer e s M J) (k : D.Transfer e s N L) :
    D.Transfer e s (M*N) (J*L) := by
  induction h with
  | add _ _ h₁ h₂ =>
    rw [Matrix.add_mul,Matrix.add_mul]
    exact h₁.add h₂
  | coeff z _ ih =>
    rw [Matrix.smul_mul,Matrix.smul_mul]
    exact ih.coeff z
  | @split P Q X hp hq hx =>
    induction k with
    | add _ _ h₁ h₂ =>
      rw [Matrix.mul_add,Matrix.mul_add]
      exact h₁.add h₂
    | coeff z _ ih =>
      rw [Matrix.mul_smul,Matrix.mul_smul]
      exact ih.coeff z
    | @split A B Y' ha hb hy =>
      rw [← mul_kronecker_mul,← map_mul,← Matrix.mul_assoc,Matrix.mul_assoc P,
        (hq.commute ha disjoint_compl_left).eq,← Matrix.mul_assoc,Matrix.mul_assoc (P*A)]
      exact Transfer.split (hp.times ha) (hq.times hb) (hx.times hy)

end Transfer

end Embed.Layout

end Exciton
