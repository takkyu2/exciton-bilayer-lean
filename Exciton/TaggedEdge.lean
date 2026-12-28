module

public import Exciton.DensityJet
public import Exciton.FluxPrice
public import Exciton.HopLie

/-! Select a single directed hopping matrix with its physical phase. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Spread Weak
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {A : E → ℝ} {x y z : X}
variable {e : E}

def retain (g : Net X E) (m : ℕ) (U β : ℝ) (A : E → ℝ) :=
  Retains (path g m U A) (observations X m) β

theorem number (g : Net X E) (m : ℕ) (U β : ℝ) (A : E → ℝ) (x : X) :
    retain g m U β A (fun _ => O m x x) :=
  Retains.occupation (path_smooth ..) (observations X m) β x

def isolate (m : ℕ) (x y : X) : Mat (Fixed X m) →ₗ[ℂ] Mat (Fixed X m) :=
  (takePart (O m x x)).comp (bracket (O m y y))

theorem isolate_hop (m : ℕ) (hx : x ≠ y) (i j : X) :
    isolate m x y (O m i j) = if i = x ∧ j = y then -O m x y else 0 := by
  simp only [isolate,LinearMap.comp_apply,lie,map_sub]
  by_cases hi : i = x
  · subst i
    by_cases hj : j = y
    · subst j; simp [hx,hx.symm,takePart_lie]
    simp [hx.symm,hj,Ne.symm hj]
  simp only [apply_ite (takePart (O m x x)),map_zero,takePart_lie,hx,hi,Ne.symm hi]
  simp

theorem single_edge (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) (hg : Proper g) (e : E)
    (he : ∀ d, g.dst d = g.dst e → g.src d = g.src e → d = e)
    (hn : ∀ d, g.src d = g.dst e → g.dst d ≠ g.src e) :
    isolate m (g.dst e) (g.src e) (drift g m U A) =
      weight (g.amp e) (A e) • (-O m (g.dst e) (g.src e)) := by
  have h₁ (d : E) : (g.dst d = g.dst e ∧ g.src d = g.src e) ↔ d = e :=
    ⟨fun h => he d h.1 h.2,by rintro rfl; simp⟩
  have h₂ (d : E) : ¬ (g.src d = g.dst e ∧ g.dst d = g.src e) :=
    fun h => hn d h.1 h.2
  have h₀ : isolate m (g.dst e) (g.src e) 1 = 0 := by simp [isolate]
  rw [drift,← Complex.coe_smul,map_sub,map_smul,h₀,smul_zero,sub_zero,kinetic,walk]
  simp [conjTranspose_sum,conjTranspose_smul,O_adj,map_add,map_sum,map_smul,
    isolate_hop m (hg e),h₂,smul_ite]
  rw [sum_eq_single e]
  · simp
  · intro d _ hde
    exact ite_eq_right (mt (h₁ d).mp hde)
  · simp

def mark (a s : ℝ) := Complex.exp ((s:ℂ) * a * Complex.I)

theorem mark_add (a b s : ℝ) : mark (a+b) s = mark a s * mark b s := by
  simp [mark,mul_add,add_mul,Complex.exp_add]

@[simp] theorem mark_zero (s : ℝ) : mark 0 s = 1 := by simp [mark]

theorem retain_edge (hg : Proper g) (m : ℕ) (U β : ℝ) (A : E → ℝ)
    (he : ∀ d, g.dst d = g.dst e → g.src d = g.src e → d = e)
    (hn : ∀ d, g.src d = g.dst e → g.dst d ≠ g.src e) (hw : 0 < g.amp e) :
    retain g m U β A (fun s => mark (A e) s • O m (g.dst e) (g.src e)) := by
  have hk := path_smooth g m U A
  have p := Retains.occupation hk (observations X m) β (g.dst e)
  have v := Retains.velocity hk (observations X m) β (g.src e)
  have h : Retains (path g m U A) (observations X m) β
      (fun s => isolate m (g.dst e) (g.src e) (path g m U A s)) :=
    (p.mul v).sub ((p.mul v).mul p) hk
  have hc := h.scale hk (-(g.amp e:ℂ)⁻¹)
  have h₀ : (g.amp e:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hx (s : ℝ) : -(g.amp e:ℂ)⁻¹ • isolate m (g.dst e) (g.src e) (path g m U A s) =
      mark (A e) s • O m (g.dst e) (g.src e) := by
    rw [path,single_edge g m U _ hg e he hn,smul_neg,neg_smul,smul_neg,neg_neg,smul_smul]
    simp [weight,mark,h₀,Pi.smul_apply]
  simp only [hx] at hc
  exact hc

end Winding

end Exciton
