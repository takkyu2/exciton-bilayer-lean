module

public import Exciton.VortExact

/-! One representative for each period and a uniquely pinned potential. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {M : Type} [AddCommGroup M] {f g : Point N → M}
    {a : ι} {c : ZMod (N i)} {q : Faces N} {u : Lines N}

variable {b d : ι → Point N → M}


def stripe (N : ι → ℕ) (v : ι → M) (i : ι) (x : Point N) :=
  if x i = 0 then v i else 0

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem closed_stripe (N : ι → ℕ) (v : ι → M) : closedLine (stripe N v) := by
  intro i j
  have he (i j : ι) (h : i ≠ j) : diff i (stripe N v j) = 0 := by
    funext x
    have ht : (x+Torus.unit N i) j = x j := tip_ne x h.symm
    simp [diff,stripe,ht]
  by_cases h : i = j
  · rw [h]
  rw [he i j h,he j i (Ne.symm h)]

omit [Fintype ι] in
theorem periods_stripe (N : ι → ℕ) [∀ i, NeZero (N i)] (v : ι → M) :
    periods (stripe N v) = v := by
  funext i
  simp [periods,stripe,loopSum]

omit [Fintype ι] in
theorem periods_add (b d : ι → Point N → M) : periods (b+d) = periods b + periods d := by
  funext i; simp [periods,loopSum,sum_add_distrib]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem normalize (f : Point N → M) :
    delta (fun x => f x - f 0) = delta f := by
  funext i x
  simp only [delta,diff]
  abel

theorem closedLine.resolve (h : closedLine b) :
    ∃ f : Point N → M, f 0 = 0 ∧ b = stripe N (periods b) + delta f := by
  have he := h.sub (closed_stripe N (periods b))
  obtain ⟨f,hf⟩ := he.integrate (by rw [periods_sub,periods_stripe,sub_self])
  exact ⟨fun x => f x - f 0,sub_self _,by rw [normalize,hf,add_sub_cancel]⟩

theorem pinned_injective (he : delta f = delta g) (hp : f 0 = g 0) : f = g := by
  have hh : delta (f-g) = 0 := by rw [delta_sub,he,sub_self]
  funext x
  have ht := diff_const (f:=f-g) (fun i => congrFun hh i) x 0
  exact sub_eq_zero.mp (ht.trans (sub_eq_zero.mpr hp))

theorem period_unique {v w : ι → M} (h : stripe N v + delta f = stripe N w + delta g)
    (hp : f 0 = g 0) : v = w ∧ f = g := by
  have he := congrArg periods h
  simp only [periods_add,periods_stripe,periods_delta,add_zero] at he
  exact ⟨he,pinned_injective (add_left_cancel (he ▸ h : stripe N w + delta f = stripe N w + delta g)) hp⟩

def level (N : ι → ℕ) (v : ι → ℤ) : Edges N := fun i _ => (v i:ℝ)/N i

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem closed_level (N : ι → ℕ) (v : ι → ℤ) : closedLine (level N v) := by
  intro i j; funext x; simp [level,diff]

omit [Fintype ι] in
theorem periods_level (N : ι → ℕ) [∀ i, NeZero (N i)] (v : ι → ℤ) :
    periods (level N v) = fun i => (v i : ℝ) := by
  funext i
  have hp : (N i:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (N i)
  simp [level,periods,loopSum,ZMod.card,nsmul_eq_mul,mul_div_cancel₀ _ hp]

theorem stripe_level (N : ι → ℕ) [∀ i, NeZero (N i)] (v : ι → ℤ) :
    ∃ f : Point N → ℝ, castLines (stripe N v) = level N v + delta f := by
  have he : castLines (stripe N v) = stripe N (fun i => (v i:ℝ)) := by
    funext i x; simp [castLines,stripe]
  rw [he]
  obtain ⟨f,hf⟩ := ((closed_stripe N (fun i => (v i:ℝ))).sub (closed_level N v)).integrate
    (by rw [periods_sub,periods_stripe,periods_level,sub_self])
  exact ⟨f,by rw [hf,add_sub_cancel]⟩

end Exciton.Boreas.Vortex
