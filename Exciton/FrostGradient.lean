module

public import Exciton.FrostDifferentiate

/-! First and second derivatives of the negative log mass, including the normalizing term. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable [FiniteDimensional ℝ E]

theorem Mild.smooth_derivative (j : Mild f g H D a) (x y : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => smooth f a (x+r • y)) (dot y (force f g a (x+s • y))) s := by
  have hh := ((j.mass_derivative x y s).log (j.mass_pos _).ne').fun_neg
  unfold smooth force
  rw [map_smul,smul_eq_mul]
  convert hh using 1
  ring

theorem Mild.force_derivative (j : Mild f g H D a) (x y : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => force f g a (x+r • y)) (reaction f g H a (x+s • y) y) s := by
  have hh := ((j.mass_derivative x y s).fun_inv (j.mass_pos _).ne').fun_smul
    (j.push_derivative x y s)
  unfold reaction force
  rw [map_smul,smul_eq_mul,smul_smul]
  convert hh using 1
  congr 2
  ring

theorem Mild.mass_cont (j : Mild f g H D a) (x y : E) :
    Continuous (fun s : ℝ => mass f a (x+s • y)) :=
  continuous_iff_continuousAt.mpr fun s => (j.mass_derivative x y s).continuousAt

theorem Mild.force_cont (j : Mild f g H D a) (x y : E) :
    Continuous (fun s : ℝ => force f g a (x+s • y)) :=
  continuous_iff_continuousAt.mpr fun s => (j.force_derivative x y s).continuousAt

theorem Mild.reaction_cont (j : Mild f g H D a) (x y w : E) :
    Continuous (fun s : ℝ => reaction f g H a (x+s • y) w) :=
  (((j.mass_cont x y).inv₀ (fun _ => (j.mass_pos _).ne')).smul
    (j.drag_continuous x y w)).add
      (((dot w).continuous_of_finiteDimensional.comp (j.force_cont x y)).smul (j.force_cont x y))

theorem Mild.linear (j : Mild f g H D a) (x : E) :
    ∃ M : E →ₗ[ℝ] E, ∀ y, M y = reaction f g H a x y := by
  refine ⟨{ toFun := reaction f g H a x
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro b e
    have hl (y : E) : dot (b+e) y = dot b y + dot e y := by
      rw [dot_swap,map_add,dot_swap b,dot_swap e]
    have hh : drag f g H a x (b+e) = fun t => drag f g H a x b t + drag f g H a x e t := by
      funext t
      simp only [drag,liftH,hl,map_add,add_smul,smul_sub,smul_add]
      abel
    simp only [reaction,hh,integral_add (j.drag_int x b) (j.drag_int x e),
      smul_add,hl,add_smul]
    abel
  intro r b
  have hl (y : E) : dot (r • b) y = r * dot b y := by
    rw [dot_swap,map_smul,smul_eq_mul,dot_swap b]
  have hh : drag f g H a x (r • b) = fun t => r • drag f g H a x b t := by
    funext t
    simp only [drag,liftH,hl,map_smul,← smul_smul,← smul_sub]
    rw [smul_comm]
  simp only [reaction,hh,integral_smul,hl,← smul_smul,RingHom.id_apply,smul_add]
  rw [smul_comm (mass f a x)⁻¹]

def response (j : Mild f g H D a) (x : E) : E →ₗ[ℝ] E :=
  (j.linear x).choose

theorem response_apply (j : Mild f g H D a) (x y : E) :
    response j x y = reaction f g H a x y :=
  (j.linear x).choose_spec y

end Exciton.Glaze
