module

public import Exciton.PhaseWord
public import Exciton.ResponseLaw

/-! Exact hop velocities tagged by arbitrary vector potentials on simple networks. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Spread Weak Magnet
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {A : E → ℝ} {x y z : X} {e : E} {a b : ℝ}

def Tagged (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) (x y : X) (a : ℝ) :=
  Test (path g m U A) (observations X m) (fun s => mark a s • O m x y)

def Ordinary (g : Net X E) :=
  (∀ e d, g.dst d = g.dst e → g.src d = g.src e → d = e) ∧
    (∀ e d, g.src d = g.dst e → g.dst d ≠ g.src e)

theorem tagged_edge (hg : Proper g) (m : ℕ) (U : ℝ) (A : E → ℝ)
    (ho : Ordinary g) (hw : 0 < g.amp e) :
    Tagged g m U A (g.dst e) (g.src e) (A e) := by
  have p := Test.number (K:=path g m U A) (P:=observations X m) (g.dst e)
  have v := Test.motion (K:=path g m U A) (P:=observations X m) (g.src e)
  have h : Test (path g m U A) (observations X m)
      (fun s => isolate m (g.dst e) (g.src e) (path g m U A s)) :=
    (p.mul v).sub ((p.mul v).mul p)
  have hc := Test.scale (-(g.amp e:ℂ)⁻¹) h
  have h₀ : (g.amp e:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hx (s : ℝ) : -(g.amp e:ℂ)⁻¹ • isolate m (g.dst e) (g.src e) (path g m U A s) =
      mark (A e) s • O m (g.dst e) (g.src e) := by
    rw [path,single_edge g m U _ hg e (ho.1 e) (ho.2 e),smul_neg,neg_smul,smul_neg,neg_neg,smul_smul]
    simp [weight,mark,h₀,Pi.smul_apply]
  simp only [hx] at hc
  exact hc

theorem Tagged.reversed (h : Tagged g m U A x y a) : Tagged g m U A y x (-a) := by
  have ht := Test.adj h (fun s => (show (path g m U A s).IsHermitian from drift_adj ..))
    (fun x => (show (observations X m x).IsHermitian from O_adj ..))
  simpa only [Tagged,conjTranspose_smul,O_adj,Complex.star_def,mark,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul] using ht

theorem Tagged.relay (h : Tagged g m U A x y a) (k : Tagged g m U A y z b) :
    Test (path g m U A) (observations X m) (fun s => mark (a+b) s •
      (O m x z - (if x = z then O m y y else 0))) := by
  unfold Tagged at *
  have hl := (h.mul k).sub (k.mul h)
  have he (s : ℝ) :
      mark a s • O m x y * mark b s • O m y z - mark b s • O m y z * mark a s • O m x y =
        mark (a+b) s • (O m x z - (if x = z then O m y y else 0)) := by
    rw [mark_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
      mul_comm (mark b s),← smul_sub]
    congr 1
    exact (lie m x y y z).trans (by simp)
  simp only [he] at hl
  exact hl


end Winding

end Exciton
