module

public import Exciton.SpinCopies

/-! Physical weak contacts with both orientations and arbitrary multiplicities determine a real hopping matrix. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {F ι : Type} [Fintype F] [DecidableEq ι]
    {u : Net Z F} {i : ι} {α : F → ι} {ψ : F → ℝ}

def connects (x y : Z) (u : Net Z F) (r : F) :=
  (u.dst r = x ∧ u.src r = y) ∨ (u.dst r = y ∧ u.src r = x)

instance (x y : Z) (u : Net Z F) (r : F) : Decidable (connects x y u r) := by
  unfold connects; infer_instance

def entries (p : X → Z) (q : Y → Z) (u : Net Z F) (α : F → ι) (i : ι) : Matrix X Y ℂ :=
  Matrix.of fun x y => ((∑ r with α r = i,
    if connects (p x) (q y) u r then u.amp r else 0 : ℝ) : ℂ)

def UniformColor (p : X → Z) (q : Y → Z) (u : Net Z F) (α : F → ι) (i : ι)
    (L : Finset X) (O' : Finset Y) (δ : ℝ) := δ * δ = 1 ∧
  ∀ r, α r = i → ∀ x y, connects (p x) (q y) u r → color L x = δ * color O' y

def UniformPhase (p : X → Z) (q : Y → Z) (u : Net Z F) (α : F → ι) (i : ι)
    (ψ : F → ℝ) (θ : ℝ) := ∀ r, α r = i → ∀ x y,
  (u.dst r = p x → u.src r = q y → ψ r = θ) ∧
  (u.dst r = q y → u.src r = p x → ψ r = -θ)

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z] [DecidableEq X] [DecidableEq Y] [Fintype F] [DecidableEq ι] in
theorem zero_phases (p : X → Z) (q : Y → Z) (u : Net Z F) (α : F → ι) (i : ι) :
    UniformPhase p q u α i 0 0 := by simp [UniformPhase]

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem UniformColor.aligned (h : UniformColor p q u α i L O' δ) :
    Aligned L O' (entries p q u α i) δ := by
  refine ⟨by simp [entries],?_,h.1⟩
  intro x y he
  by_contra hn
  have hh (r : F) (hr : r ∈ univ.filter (fun r => α r = i)) :
      ¬connects (p x) (q y) u r :=
    fun tr => hn (h.2 r (mem_filter.mp hr).2 x y tr)
  apply he
  simp only [entries,of_apply,Complex.ofReal_eq_zero]
  exact sum_eq_zero fun r hr => ite_eq_right (hh r hr)


end Embed

end Exciton
