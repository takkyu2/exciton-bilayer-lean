module

public import Exciton.CragFinish

/-! The final projection is independent of the local sweep and preserves all curls and means. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}

variable {d₀ : I → ℕ} {k₀ : ℕ} {f₀ : I → T₀ → ℝ}


def quiet (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] : Submodule ℝ (Wind N) where
  carrier := {p | ∀ x, divg A p x = 0}
  zero_mem' := by simp [divg,bd,mainCol]
  add_mem' hp hq := fun x => by rw [div_add,hp x,hq x,add_zero]
  smul_mem' a _ hp := fun x => by rw [div_smul,hp x,mul_zero]

def whole (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] := screen (E:=Wind N) (quiet A N)

theorem whole_fix (hp : ∀ x, divg A p x = 0) : whole A N p = p :=
  screen_fix (S:=quiet A N) hp

theorem cap_whole (h : Patch A univ l) : cap l = whole A N := by
  apply LinearMap.ext
  intro p
  symm
  apply resolve (S:=quiet A N)
  · exact fun x => no_div h p x (mem_univ x)
  intro z hz
  have he : cov l z = 0 :=
    h.zero (fun i _ => (star_dot ..).trans (hz i))
  rw [cap_apply,sub_sub_cancel,dot_cov,he,dot_swap,map_zero]

theorem whole_sub (A : ι → ℝ) (p : Wind N) (T : Finset (Point N)) :
    p-whole A N p ∈ zone A T := by
  obtain ⟨l,h,_⟩ := (sheet_nil (starG (N:=N) A)).grow (subset_univ _)
  rw [← cap_whole h,cap_apply,sub_sub_cancel]
  exact cov_zone h _ _

theorem whole_mirror (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    Mirror (whole A N) := screen_mirror _

theorem whole_grad (A : ι → ℝ) (u : Point N → ℝ) : whole A N (grad A u) = 0 := by
  apply resolve (S:=quiet A N) (Submodule.zero_mem _)
  intro z hz
  rw [sub_zero,dot_swap,grad_dot]
  exact sum_eq_zero fun x _ => by rw [hz x,mul_zero]

end Exciton.Boreas
