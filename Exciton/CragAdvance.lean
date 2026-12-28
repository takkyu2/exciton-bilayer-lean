module

public import Exciton.CragSeen

/-! Construct the next geometric stage from the rank inequalities alone. -/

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

variable {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}

variable {d₀ : I → ℕ} {k₀ : ℕ} {f₀ : I → T₀ → ℝ}


variable (g : Waves A a c d₀ V)
include g

theorem Waves.sep (k : ℕ) : Separated (sites c d₀ k) (clock k) := by
  intro i j hn
  have he := batch_iff.mp i.property
  have hv := batch_iff.mp j.property
  have ht := g.apart i.val j.val (fun hh => hn (Subtype.ext hh)) (he.trans hv.symm).le
  rwa [he] at ht

theorem Waves.clear (k : ℕ) : Clear (sites c d₀ k) (clock k) (pending c d₀ (k+1)) := by
  rintro i _ ⟨j,hj,rfl⟩
  have he := batch_iff.mp i.property
  have hh : d₀ i.val < d₀ j := he.trans_lt hj
  have ht := g.apart _ _ (ne_of_apply_ne _ hh.ne) hh.le
  rwa [he] at ht

theorem Waves.next (hs : Stamp S π₀ (clock k₀) (pending c d₀ k₀)) :
    Stamp (S ∪ Blocks (sites c d₀ k₀) (rad (clock k₀)))
      (merge (sites c d₀ k₀) (clock k₀) ∘ π₀) (clock (k₀+1)) (pending c d₀ (k₀+1)) := by
  have he : pending c d₀ (k₀+1) ⊆ pending c d₀ k₀ := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,by omega,rfl⟩
  exact (hs.up (g.sep k₀) he (g.clear k₀)).weaken (clock_strict (Nat.lt_succ_self _)) (fun _ h => h)

theorem Waves.round (h : Seen c d₀ k₀ S Z₁) (hs : Stamp S π₀ (clock k₀) (pending c d₀ k₀)) :
    RoundData A a S Z₁ (clock k₀) (sites c d₀ k₀) π₀ := by
  refine ⟨g.coef,fun i => ?_,clock_pos _,g.sep _,h.order g,hs.weaken le_rfl ?_⟩
  · simpa only [batch_iff.mp i.property] using g.side i.val
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,(batch_iff.mp i.property).ge,rfl⟩

theorem Waves.lightAt (k : ℕ) (i : batch d₀ k) (s t : T₀) :
    Light (sites c d₀ k i) (clock k) (limit k)
      (restrictTo (batch d₀ k) V i s - restrictTo (batch d₀ k) V i t) := by
  simpa only [sites,restrictTo,batch_iff.mp i.property] using g.light i.val s t

end Exciton.Boreas
