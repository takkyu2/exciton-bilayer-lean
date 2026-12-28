module

public import Exciton.MicaVote

/-! Moving the observation with exactly the same local shifts and restrictions as the density. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {I : Type} [Fintype I] [Nonempty I] {U : I → E → ℝ} {G : I → E → E}
    {J : I → E → E →ₗ[ℝ] E} {ρ : I → ℝ} {q : I → E} {R : I → E → ℝ} {P : I → E → E}

def moveTest (L : E →ₗ[ℝ] E) (r : E → ℝ) (q : I → E) (i : I) (x : E) :=
  r (L x+q i)
def moveGrad (L : E →ₗ[ℝ] E) (b : E → E) (q : I → E) (i : I) (x : E) :=
  L (b (L x+q i))

def elect (L : E →ₗ[ℝ] E) (f r : E → ℝ) (q : I → E) (ρ : I → ℝ) :=
  ballot (shiftedU L f q ρ) (moveTest L r q)
def elected (L : E →ₗ[ℝ] E) (f : E → ℝ) (g : E → E) (r : E → ℝ) (b : E → E)
    (q : I → E) (ρ : I → ℝ) :=
  voter (shiftedU L f q ρ) (slopes L g q) (moveTest L r q) (moveGrad L b q)

variable [FiniteDimensional ℝ E]

omit [Fintype I] [Nonempty I] in
theorem Mirror.traced (hl : Mirror L) (hr : Traced r b) (q : I → E) (i : I) :
    Traced (moveTest L r q i) (moveGrad L b q i) := by
  obtain ⟨K,hk,hK⟩ := hr.val.limit
  obtain ⟨R,hR,h₁⟩ := hr.grad.limit
  refine ⟨⟨fun x y => ?_,K,hk,fun x => hK _⟩,⟨fun x y => ?_,R,hR,
    fun x => (hl.bound _).trans (h₁ _)⟩,fun x y t => ?_⟩
  · simp only [moveTest,shift_line]
    exact hr.val.cont ..
  · simp only [moveGrad,shift_line]
    exact L.continuous_of_finiteDimensional.comp (hr.grad.cont ..)
  simp only [moveTest,moveGrad,shift_line,hl.symm]
  exact hr.slope ..

omit [Fintype I] [Nonempty I] in
theorem Mirror.quiet (hl : Mirror L) (hg : Quiet g) (q : I → E) (i : I) :
    Quiet (slopes L g q i) := by
  obtain ⟨K,hk,hK⟩ := hg.limit
  refine ⟨fun x y => ?_,K+‖q i‖,by positivity,fun x =>
    (hl.bound _).trans ((norm_add_le ..).trans (add_le_add_left (hK _) _))⟩
  simp only [slopes,shiftG,shift_line]
  exact L.continuous_of_finiteDimensional.comp ((hg.cont ..).add continuous_const)

theorem Mirror.elect (hl : Mirror L) (j : Jet f g H D) (hg : Quiet g) (hr : Traced r b)
    (q : I → E) (ρ : I → ℝ) :
    Traced (Glaze.elect L f r q ρ) (elected L f g r b q ρ) :=
  ballot_traced (J:=jets L H q) (fun i => hl.shift j (q i) (ρ i)) (hl.quiet hg q) (hl.traced hr q)

end Exciton.Glaze
