module

public import Exciton.MicaRemote
public import Exciton.MicaBegin
public import Exciton.CragTake

/-! Initialize the joint bounds for a bounded potential with a small mixed Hessian. -/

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



variable {φ : Wind N → ℝ} {K : ℝ}

def LocalReading (w : Wind N) (r : Wind N → ℝ) :=
  ∃ b, Traced r b ∧ ∀ u : Point N → ℝ, (∀ x, 0 < u x) → (∀ x, Slow 0 x u) →
    ∀ p, ‖weight u (b p)‖ ≤ (1/100000)*‖weight u w‖

theorem MildField.begin_read (h : MildField φ (1/15000)) (hK : ∀ p, |φ p| ≤ K) (A : ι → ℝ) :
    ∃ g H, Base (tests A N) φ g H (1/12500) ∧
      ∀ w K r, (∀ p, |r p| ≤ K) → LocalReading w r → Recorded (tests A N) H (1/12500) w K r := by
  obtain ⟨g,H,j,h₁⟩ := h
  refine ⟨g,H,⟨j.enlarge (by norm_num),j.quiet (by norm_num) hK,?_⟩,?_⟩
  · rintro W B ⟨⟨u,hu,rfl⟩,hb,_⟩ p
    have he : augment H (fun _ => 0) p = fun y => H p y := funext fun y => add_zero _
    simpa only [he,map_zero,norm_zero] using
      start_affine (b:=fun _ => 0) (z:=0) (H:=H) (x:=p) (h₁ u hu.pos hu.base p)
        (by simp) hb
  · rintro w K' r hk ⟨b,hr,hb⟩
    refine ⟨hk,b,hr,?_⟩
    rintro W B ⟨⟨u,hu,rfl⟩,hf,_⟩ p
    exact start_affine (b:=b) (H:=H) (x:=p) (h₁ u hu.pos hu.base p)
      (hb u hu.pos hu.base p) hf

theorem remote_cost (k : ℕ) : 1/12500 + payment k ≤ 1/12000 := by
  linarith only [payment_le k]

end Exciton.Boreas
