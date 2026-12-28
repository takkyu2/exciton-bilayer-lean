module

public import Exciton.CragAdvance

/-! All generations of separated inputs in the original integral, without a factor per center. -/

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


def tests (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] :=
  Panel A (∅ : Finset (Point N)) ∅ []

variable [Fintype T₀] [Nonempty T₀]

def Track (A : ι → ℝ) (c : I → Point N) (d₀ : I → ℕ) (V : I → T₀ → Wind N)
    (f : I → T₀ → ℝ) (k : ℕ) (S : Finset (Point N)) (Z₁ : Set (Point N × ℕ))
    (π₀ : Point N → Point N) (l : List (Wind N)) :=
  Seen c d₀ k S Z₁ ∧ Stamp S π₀ (clock k) (pending c d₀ k) ∧ Patch A S l ∧
  Run (tests A N) (Panel A S Z₁ l) LinearMap.id (cap l) (zone A S) l
    (Bath.total (restrictTo (prior d₀ k) V)) (Bath.total (restrictTo (prior d₀ k) f)) (toll k)

omit [Nonempty T₀] in
theorem track_zero (A : ι → ℝ) (c : I → Point N) (d₀ : I → ℕ)
    (V : I → T₀ → Wind N) (f : I → T₀ → ℝ) : Track A c d₀ V f 0 ∅ ∅ id [] := by
  refine ⟨⟨by simp,by simp⟩,stamp_empty ..,sheet_nil _,?_⟩
  have he : cap ([] : List (Wind N)) = LinearMap.id := LinearMap.ext cap_empty
  rw [prior_start,he]
  exact run_empty _ _ _ _

theorem Track.next (h : Track A c d₀ V f₀ k₀ S Z₁ π₀ l) (g : Waves A a c d₀ V)
    (hm : March A S (sites c d₀ k₀) (rad (clock k₀)) l b) :
    Track A c d₀ V f₀ (k₀+1) (S ∪ Blocks (sites c d₀ k₀) (rad (clock k₀)))
      (more Z₁ (sites c d₀ k₀) (clock k₀)) (merge (sites c d₀ k₀) (clock k₀) ∘ π₀) (l++b) := by
  obtain ⟨hs,ht,hq,hr⟩ := h
  refine ⟨hs.up,g.next ht,hm.1,?_⟩
  have hh := (g.round hs ht).step hm (limit_pos _).le (limit_small _) (g.lightAt k₀)
    (restrictTo (batch d₀ k₀) f₀)
  rw [prior_succ,toll]
  apply Run.merge _ (prior_apart d₀ k₀)
  exact hr.append hh (toll_nn _) (by positivity) hq.frame (fun _ _ => rfl)
    (fun p hp => patch_member hm.1 (List.mem_append.mpr (Or.inr hp)) _)
    (zone_inc A subset_union_left) (hs.total g)

theorem Waves.track (g : Waves A a c d₀ V) (f : I → T₀ → ℝ) (k : ℕ) :
    ∃ S Z₁ π₀ l, Track A c d₀ V f k S Z₁ π₀ l := by
  induction k with
  | zero => exact ⟨_,_,_,_,track_zero ..⟩
  | succ k ih =>
    obtain ⟨_,_,_,_,h⟩ := ih
    obtain ⟨b,hb⟩ := march h.2.2.1 (sites c d₀ k) (rad (clock k))
    exact ⟨_,_,_,_,h.next g hb⟩

end Exciton.Boreas
