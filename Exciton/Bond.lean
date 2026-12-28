module

public import Exciton.Activity
public import Exciton.Tilt

/-! Analytic continuation of the hopping parameters in the given canonical sector. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Expansion NormedSpace

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E} {m : ℕ}

def phase (t a : ℝ) (z : ℂ) := (t:ℂ) * Complex.exp ((a * Complex.I) * z)
def link (m : ℕ) (x y : X) (c d : ℂ) :=
  c • (O m x y ⊗ₖ (1 : Mat (Fixed X m))) +
  d • ((1 : Mat (Fixed X m)) ⊗ₖ O m x y)

def bond (g : Net X E) (m : ℕ) (β : ℝ) (A B : E → ℝ) (z : ℂ) (e : E) :=
  β • (link m (g.dst e) (g.src e) (phase (g.amp e) (A e) z) (phase (g.amp e) (-B e) z) +
    link m (g.src e) (g.dst e) (phase (g.amp e) (-A e) z) (phase (g.amp e) (B e) z))

def localPart (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) (U β : ℝ) : Mat (Sector X m) :=
  (-β) • (U • ((m:ℂ) • (1 : Mat (Sector X m)) - ∑ x : X, O m x x ⊗ₖ O m x x))

def matrix (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) (z : ℂ) :=
  localPart X m U β + ∑ e, bond g m β A B z e

theorem phase_real (t a s : ℝ) : phase t a s = weight t (s * a) := by
  simp only [phase,weight,Complex.ofReal_mul]
  congr 2
  ring

theorem matrix_real (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) (s : ℝ) :
    matrix g m U β A B s = (-β) • H g m U (s • A) (s • B) := by
  rw [matrix,H_pair hg,localPart]
  simp only [bond,link,phase_real,kinetic,walk,conjTranspose_sum,conjTranspose_smul,
    Complex.star_def,weight_conj,O_adj,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,mul_neg,
    neg_neg,add_kronecker,kronecker_add,kron_sum_left,kron_sum_right,smul_kronecker,
    kronecker_smul,← Finset.smul_sum,sum_add_distrib]
  module

theorem matrix_one (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    matrix g m U β A B 1 = (-β) • H g m U A B := by
  simpa only [Complex.ofReal_one,one_smul] using matrix_real hg m U β A B 1

theorem matrix_zero (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    matrix g m U β A B 0 = (-β) • H g m U 0 0 := by
  simpa only [Complex.ofReal_zero,zero_smul] using matrix_real hg m U β A B 0

theorem link_bound (m : ℕ) (x y : X) (c d : ℂ) :
    Bound (link m x y c d) (‖c‖ + ‖d‖) := by
  have h := O_bound m x y
  simpa only [link,mul_one] using ((h.left (K := Fixed X m)).smul c).add
    ((h.right (K := Fixed X m)).smul d)

omit [Fintype E] in
theorem bond_real (g : Net X E) (m : ℕ) (β : ℝ) (A B : E → ℝ) (s : ℝ) (e : E) :
    Bound (bond g m β A B s e) (4 * |β| * |g.amp e|) := by
  unfold bond
  apply (((link_bound ..).add (link_bound ..)).real β).mono
  simp only [phase_real,weight_abs]
  exact le_of_eq (by ring)

variable [DecidableEq E]

/-- Keep the intra-cell bonds and the subset S of weak bonds. -/
def retained (Ω S : Finset E) := (univ : Finset E) \ (Ω \ S)

theorem keep {Ω S : Finset E} {e : E} : e ∈ retained Ω S ↔ e ∉ Ω ∨ e ∈ S := by
  simp [retained,imp_iff_not_or]

theorem matrix_mask (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) (z : ℂ) (Ω S : Finset E) :
    active Ω (matrix g m U β A B z) (bond g m β A B z) (mask S) =
      localPart X m U β + ∑ e ∈ retained Ω S, bond g m β A B z e := by
  rw [active_mask,matrix,add_sub_assoc,retained,sum_sdiff_eq_sub (subset_univ _)]

end Weak
end Exciton
