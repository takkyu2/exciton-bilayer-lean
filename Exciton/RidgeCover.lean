module

public import Exciton.RidgeScene

/-! The covariance criterion for all later spatial weights and their inverses. -/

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


theorem Scene.cover (g : Scene A S c n F₀ u₀) (hv : ∀ x, 0 < v x)
    (hs : ∀ i, Slow n (c i) v) (hf : Flat S v) :
    Cover (nearQ n F₀ u₀) (projected A S) (weight v) (matrix c n) headroom := by
  let w := fun x => (v x)⁻¹
  have he (x) : w x * v x = 1 := inv_mul_cancel₀ (hv x).ne'
  refine ⟨weight_sym _,weight w,fun i => v (c i),fun i => w (c i),weight_inv he,
    g.sep.small g.coef.dim hv hs,fun i => mul_inv_cancel₀ (hv _).ne',g.overlap hv hs hf,?_⟩
  exact g.overlap (fun x => inv_pos.mpr (hv x)) (fun i => (hs i).inv hv) hf.inv

omit [DecidableEq I] [Fintype I] in
theorem Scene.pair (g : Scene A S c n F₀ u₀) (i : I) (p q : Wind N) :
    dot (nearQ n F₀ u₀ i p) (farP n F₀ u₀ i q) = dot p q :=
  weight_dual (focus_pair (g.coat i).pos _ _) _ _

omit [Fintype I] in
theorem Scene.apart (g : Scene A S c n F₀ u₀) (he : α ≤ 1)
    (hh : ∀ i a b, ‖farP n F₀ u₀ i (V i a - V i b)‖ ≤ α) :
    Apart (nearQ n F₀ u₀) V α (matrix c n) :=
  seed he g.coat g.band hh _ (fun _ _ hn => ite_eq_right (Ne.symm hn))

end Exciton.Boreas
