module

public import Exciton.FixedRoute
public import Exciton.NoCross

/-! Extending the flat bottom to a pair of physical chemical potentials. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {v : Mode X} {u : Tilt}
    {β U μ t h : ℝ} {K : Op (Mode X)}


omit [Fintype X] [DecidableEq X] in
theorem swing_small (d : Pairing X) (hp : 0 < U) (hu : U ≤ scale)
    (hm : |μ| ≤ 3*U/8) (ht : |t| ≤ 1/4) (b : Bool) :
    |(t • swing d U μ) b| ≤ 98/100 := by
  have hh : |swing d U μ b| ≤ 2 := by
    unfold scale at hu
    cases b <;> cases he : d.dilute <;> simp only [swing,Orbital.potential,he,
      Bool.false_eq_true,ite_true,ite_false,abs_le] <;> constructor <;>
      linarith [(abs_le.mp hm).1,(abs_le.mp hm).2]
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul ht hh (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem route_affine (d : Pairing X) (g : Net X E) (Ω : Finset E) (U μ t : ℝ) :
    -route d g Ω U μ t = -route d g Ω U μ 0 +
      t • -(accelerate U • source d (atReal (swing d U μ))) := by
  have he (s : ℝ) : source d (atReal (s • swing d U μ)) =
      s • source d (atReal (swing d U μ)) := by
    rw [source,source,← diagonal_smul]
    congr 1
    funext i
    simp only [couple,atReal,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [route,route,chemical,chemical,he t,he 0,zero_smul,add_zero,smul_add,neg_add,smul_neg,
    smul_comm t (accelerate U)]

theorem bottom_rescale {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A B : Mat I} (h : A.IsHermitian) (k : B.IsHermitian) {a : ℝ}
    (hp : 0 < a) (he : A = a • B) :
    bottom h = a * bottom k := by
  subst A
  exact bottom_scale k hp h

theorem route_bottom (d : Pairing X) (g : Net X E) (Ω : Finset E)
    (hp : 0 < U) (μ t : ℝ) :
    bottom (route_herm d g Ω U μ t) = accelerate U *
      bottom (chemical_hermitian (model_adj d g Ω U 0 0) d (t • swing d U μ)).neg := by
  apply bottom_rescale _ _ (by unfold accelerate; positivity)
  rw [route,smul_neg]

theorem Slow.endpoint (h : Slow g Ω U) (d : Pairing X)
    (hm : |μ| ≤ 3*U/8) {c : ℝ}
    (hb : ∀ u : Tilt, (∀ b, |u b| ≤ 98/100) →
      bottom (chemical_hermitian (model_adj d g Ω U 0 0) d u).neg = c) :
    bottom (chemical_hermitian (model_adj d g Ω U 0 0) d (swing d U μ)).neg = c := by
  have hp : 0 < accelerate U := div_pos (by norm_num) h.pos
  have ht : bottom (route_herm d g Ω U μ 1) = accelerate U * c := by
    apply no_cross (W := fun t => -route d g Ω U μ t) (route_herm d g Ω U μ)
      (route_affine d g Ω U μ)
    · intro t ht
      rw [route_bottom d g Ω h.pos,hb _ (swing_small d h.pos h.tiny hm ht)]
    exact fun _ ht => Protected.simple _ (h.secure d hm ht)
  rw [route_bottom d g Ω h.pos] at ht
  simpa only [one_smul] using mul_left_cancel₀ hp.ne' ht

end Exciton.Cold
