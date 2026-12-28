module

public import Exciton.CoveSigned

/-! Resolve the exact absolutely convergent sum into the two classes of labels. -/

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


variable [DecidableEq I]

abbrev remoteAt (A : ι → ℝ) (Λ : ℝ) (c₀ : I → Point N) (d₀ : I → ℕ)
    (x y : Point N) (V : I → Label → Wind N) (f₀ : I → Label → ℝ) :=
  central A Λ (Bath.total (farMap c₀ d₀ x y V)) (Bath.total (farMap c₀ d₀ x y f₀))

theorem split_central (c₀ : I → Point N) (d₀ : I → ℕ) (x y : Point N)
    (V : I → Label → Wind N) (f₀ : I → Label → ℝ) (f : Wind N → ℝ)
    (T : Tail L J) (z : J × (ι → ℤ)) :
    exp (T.fee z.1) * central A Λ (Bath.total V) (Bath.total f₀) f (remnant A Λ T z) =
      ∑ σ, share A Λ (closeMap c₀ d₀ x y V) (closeMap c₀ d₀ x y f₀) T
        (remoteAt A Λ c₀ d₀ x y V f₀ f) σ z := by
  let P := nearRow c₀ d₀ x y
  let E := Equiv.piEquivPiSubtypeProd P (fun _ => Label)
  let g (u : (Nearby c₀ d₀ x y → Label) × (Remote c₀ d₀ x y → Label)) :=
    exp (T.fee z.1 - Bath.total (closeMap c₀ d₀ x y f₀) u.1) *
      (exp (-Bath.total (farMap c₀ d₀ x y f₀) u.2) *
        anchored A Λ f (Bath.total (closeMap c₀ d₀ x y V) u.1 +
          remnant A Λ T z + Bath.total (farMap c₀ d₀ x y V) u.2))
  have h (σ : I → Label) : exp (T.fee z.1) * (exp (-Bath.total f₀ σ) *
      anchored A Λ f (remnant A Λ T z + Bath.total V σ)) = g (E σ) := by
    unfold g E Bath.total
    rw [← Fintype.sum_subtype_add_sum_subtype P (fun i => V i (σ i)),
      ← Fintype.sum_subtype_add_sum_subtype P (fun i => f₀ i (σ i))]
    simp only [Equiv.piEquivPiSubtypeProd_apply,closeMap,farMap,← mul_assoc,← exp_add]
    congr 2
    · ring
    · abel
  unfold share remoteAt central
  simp_rw [mul_sum,h]
  rw [E.sum_comp,Fintype.sum_prod_type]

theorem GaussianDomain.distribute (d : GaussianDomain A N Λ) (hs : Suite A Λ a F c e)
    (T : Tail L J) (hf : Dominated f) (x y : Point N) :
    HasSum (fun z => ∑ σ, share A Λ (closeMap c (genAt F) x y (shifts A Λ F e))
      (closeMap c (genAt F) x y (fees F)) T
        (remoteAt A Λ c (genAt F) x y (shifts A Λ F e) (fees F) f) σ z)
      (combined A Λ (L++F.map Prod.snd) f 0) := by
  have he := d.apportion_signed hs T hf 0
  convert he using 1
  funext z
  rw [apportioned,add_zero]
  exact (split_central c (genAt F) x y (shifts A Λ F e) (fees F) f T z).symm

end Exciton.Boreas.Vortex
