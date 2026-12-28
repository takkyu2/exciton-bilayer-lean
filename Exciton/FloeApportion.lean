module

public import Exciton.FloeStill

/-! Resolve a branch into the central integral at each displaced winding. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

def centerAt (A : ι → ℝ) (Λ : ℝ) (F : List (ℕ × Packet N)) (e : Row F → Edges N) :=
  central A Λ (Bath.total (shifts A Λ F e)) (Bath.total (fees F))

def apportioned (A : ι → ℝ) (Λ : ℝ) (F : List (ℕ × Packet N)) (e : Row F → Edges N)
    (T : Tail L J) (f : Wind N → ℝ) (p : Wind N) (z : J × (ι → ℤ)) :=
  exp (T.fee z.1) * centerAt A Λ F e f (lattice A Λ (T.field A Λ) z + p)

theorem GaussianDomain.apportion (d : GaussianDomain A N Λ) (hs : Suite A Λ a F c e)
    (T : Tail L J) (hf : Dominated f) (hn : ∀ p, 0 ≤ f p) (p : Wind N) :
    HasSum (apportioned A Λ F e T f p) (combined A Λ (L++F.map Prod.snd) f p) := by
  let V := Bath.total (shifts A Λ F e)
  let b := Bath.total (fees F)
  let g (j : J) (σ : Row F → Label) (k : ι → ℤ) :=
    anchored A Λ f (T.field A Λ j + V σ + winding A N Λ k + p)
  have hg (j σ) : Summable (g j σ) := d.wound hf _ _
  let m := apportioned A Λ F e T f p
  have hu (j k) : m (j,k) = exp (T.fee j) * ∑ σ, exp (-b σ) * g j σ k := by
    refine congrArg (_ * ·) (sum_congr rfl fun σ _ => ?_)
    unfold g V b
    congr 2
    unfold lattice
    simp only
    abel
  have hp (z) : 0 ≤ m z := by
    rw [show m z = _ from hu z.1 z.2]
    exact mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ =>
      mul_nonneg (exp_pos _).le (anchored_nn hn _))
  have hm : Summable m := by
    refine (summable_prod_of_nonneg hp).mpr ⟨fun j => ?_,(hasSum_fintype _).summable⟩
    simp_rw [hu]
    exact (hasSum_sum (fun σ _ => ((hg j σ).mul_left (exp (-b σ))).hasSum)).summable.mul_left _
  have he : ∑' z, m z = combined A Λ (L++F.map Prod.snd) f p := by
    rw [hm.tsum_prod,tsum_fintype,combined,T.read]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [hu,tsum_mul_left]
    rw [Summable.tsum_finsetSum (fun σ _ => (hg j σ).mul_left (exp (-b σ)))]
    refine congrArg (_ * ·) (sum_congr rfl fun σ _ => ?_)
    rw [tsum_mul_left,(hs.lifts T j σ).orbit]
    rfl
  rw [← he]
  exact hm.hasSum

end Exciton.Boreas.Vortex
