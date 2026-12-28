module

public import Exciton.CragLoop

/-! Complete the gradient integral and recover the original set of all sign configurations. -/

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


def Endpoints (N : ι → ℕ) [∀ i, NeZero (N i)] (X Y : Wind N →ₗ[ℝ] Wind N) :=
  X = LinearMap.id ∧ Y = 0

variable [Fintype T₀]

def directions (I : Type) [Fintype I] (T : Type) : (I → T) ≃ (↥(univ : Finset I) → T) :=
  let e : I ≃ ↥(univ : Finset I) :=
    ⟨fun i => ⟨i,mem_univ i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  e.arrowCongr (Equiv.refl _)

omit [DecidableEq I] [Fintype T₀] in
theorem directions_sum {M : Type} [AddCommGroup M] (v : I → T₀ → M) (x : I → T₀) :
    Bath.total v x = Bath.total (restrictTo univ v) (directions I T₀ x) :=
  (sum_coe_sort univ (fun i => v i (x i))).symm

theorem Track.finish (h : Track A c d₀ V f₀ k₀ S Z₁ π₀ l) (hk : prior d₀ k₀ = univ) :
    ∃ m, Patch A univ m ∧ Run (tests A N) (Endpoints N) LinearMap.id (cap m)
      (zone A S) m (Bath.total V) (Bath.total f₀) (toll k₀) := by
  obtain ⟨b,hb,_⟩ := h.2.2.1.grow (subset_univ _)
  have hf := h.2.2.2.finish hb.frame.suffix (fun _ hp => hb.frame.cross hp)
    (fun p hp => patch_member hb (List.mem_append.mpr (Or.inr hp)) _)
    (Ω'':=Endpoints N) ⟨rfl,rfl⟩ (fun _ _ he => by
      obtain ⟨rfl,rfl⟩ := he
      exact finish_route hb)
  have he : (cap b).comp (cap l) = cap (l++b) := LinearMap.ext hb.frame.cap_split
  rw [he,hk] at hf
  exact ⟨_,hb,hf.reindex (directions I T₀) (directions_sum V) (directions_sum f₀)⟩

variable [Nonempty T₀]

theorem Waves.full (g : Waves A a c d₀ V) (f : I → T₀ → ℝ) :
    ∃ k S l, Patch A univ l ∧
      (∀ p, (∀ i, p ∈ zone A (ball (c i) (rad (clock (d₀ i))))) → p ∈ zone A S) ∧
      Run (tests A N) (Endpoints N) LinearMap.id (cap l) (zone A S)
        l (Bath.total V) (Bath.total f) (toll k) := by
  obtain ⟨k,hk⟩ := prior_done d₀
  obtain ⟨S,_,_,_,h⟩ := g.track f k
  obtain ⟨l,hq,hr⟩ := h.finish hk
  refine ⟨k,S,l,hq,fun p hp x hx => ?_,hr⟩
  obtain ⟨i,_,hi⟩ := h.1.cover x hx
  exact hp i x (mem_ball.mpr hi)

end Exciton.Boreas
