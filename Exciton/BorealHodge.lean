module

public import Exciton.BorealForms

/-! A closed and divergence-free anisotropic field is harmonic in every component. -/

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


omit [∀ i, NeZero (N i)] in
theorem lap_main (h : ClosedAt A p x) (h' : ∀ j, ClosedAt A p (x-Torus.unit N j)) (i : ι) :
    lap A (mainCol p i) x = A i * (divg A p (x+Torus.unit N i) - divg A p x) := by
  rw [lap,divg,divg,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [bd,sq,mul_assoc,mul_sub (A j), (h' j).1 j i,h.1 j i]
  simp only [fd,bd]
  rw [show x-Torus.unit N j+Torus.unit N i = x+Torus.unit N i-Torus.unit N j by abel]
  ring

omit [∀ i, NeZero (N i)] in
theorem lap_aux (h : ClosedAt A p x) (h' : ∀ j, ClosedAt A p (x-Torus.unit N j))
    (k : ι ⊕ Bool) : lap A (col p (Sum.inr k)) x = 0 := by
  rw [lap]
  exact sum_eq_zero fun i _ => by rw [bd,h.2,(h' i).2,sub_zero,mul_zero]

def Calm (A : ι → ℝ) (S : Finset (Point N)) (p : Wind N) :=
  ∀ x ∈ S, ClosedAt A p x ∧ divg A p x = 0

theorem Calm.harm (hc : Calm A S p) (hb : ball o r ⊆ S) (k : Slot ι) :
    Harm A o r (col p k) := by
  intro x hx
  have he := hc x (hb (mem_ball.mpr hx.le))
  have hh (i : ι) : ClosedAt A p (x-Torus.unit N i) :=
    (hc _ (hb (mem_ball.mpr ((back o x i).1.trans hx)))).1
  rcases k with i|k
  · change lap A (mainCol p i) x = _
    rw [lap_main he.1 hh,(hc _ (hb (mem_ball.mpr ((along o x i).1.trans hx)))).2,
      he.2,sub_zero,mul_zero]
  exact lap_aux he.1 hh k

end Exciton.Boreas
