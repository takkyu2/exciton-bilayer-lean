module

public import Exciton.CoveSpill
public import Exciton.FloeApportion

/-! Decompose integrals of signed tests by absolute summability. -/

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

variable {I : Type} [Fintype I] {d₀ : I → ℕ} {V : I → Label → Wind N}
    {f₀ : I → Label → ℝ} {c₀ : I → Point N}
    {T : Tail L J} {σ : I → Label} {r₀ : Wind N → ℝ}

variable {F₁ F₂ : ℕ → Finset (Point N)} {k : ℕ} {τ : Label}
    {z₀ : J × (ι → ℤ)}

variable {Z₀ M₀ C₀ : Wind N → ℝ} {S₀ : Wind N → Prop}


theorem GaussianDomain.apportion_signed (d : GaussianDomain A N Λ) (hs : Suite A Λ a F c e)
    (T : Tail L J) (hf : Dominated f) (p : Wind N) :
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
  have hm : Summable m := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun z => norm_nonneg (m z))).mpr
      ⟨fun j => ?_,(hasSum_fintype _).summable⟩
    simp_rw [hu]
    exact ((hasSum_sum (fun σ _ => ((hg j σ).mul_left (exp (-b σ))).hasSum)).summable.mul_left _).norm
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
