module

public import Exciton.MicaRation

/-! Sum all shifts outside a protected set with one spatially weighted Lipschitz estimate. -/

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

variable [Fintype T₀] [Nonempty T₀]

def Outlying (c : I → Point N) (d₀ : I → ℕ) (Y₀ : Set (Point N)) :=
  ∀ i, ∀ y ∈ Y₀, gap (clock (d₀ i)) ≤ distance (c i) y

def MarkedTrack (A : ι → ℝ) (c : I → Point N) (d₀ : I → ℕ) (Y₀ : Set (Point N))
    (V : I → T₀ → Wind N) (f : I → T₀ → ℝ) (k : ℕ) (S : Finset (Point N))
    (Z₁ : Set (Point N × ℕ)) (π₀ : Point N → Point N) (l : List (Wind N)) :=
  Seen c d₀ k S Z₁ ∧ Stamp S π₀ (clock k) (pending c d₀ k) ∧ Stamp S π₀ (clock k) Y₀ ∧
    Patch A S l ∧ JointRun (tests A N) (Panel A S Z₁ l) LinearMap.id (cap l) (zone A S)
      (still A S) l (Bath.total (restrictTo (prior d₀ k) V))
      (Bath.total (restrictTo (prior d₀ k) f)) (payment k)

omit [Nonempty T₀] in
theorem marked_zero (A : ι → ℝ) (c : I → Point N) (d₀ : I → ℕ) (Y₀ : Set (Point N))
    (V : I → T₀ → Wind N) (f : I → T₀ → ℝ) : MarkedTrack A c d₀ Y₀ V f 0 ∅ ∅ id [] := by
  refine ⟨⟨by simp,by simp⟩,stamp_empty ..,stamp_empty ..,sheet_nil _,?_⟩
  have he : cap ([] : List (Wind N)) = LinearMap.id := LinearMap.ext cap_empty
  rw [prior_start,he,payment]
  exact joint_empty V f _ _ _

theorem MarkedTrack.next (h : MarkedTrack A c d₀ Y₀ V f₀ k₀ S Z₁ π₀ l) (g : Waves A a c d₀ V)
    (hk : ∀ i, 20 ≤ d₀ i) (ho : Outlying c d₀ Y₀) (hm : March A S (sites c d₀ k₀) (rad (clock k₀)) l b) :
    MarkedTrack A c d₀ Y₀ V f₀ (k₀+1) (S ∪ Blocks (sites c d₀ k₀) (rad (clock k₀)))
      (more Z₁ (sites c d₀ k₀) (clock k₀)) (merge (sites c d₀ k₀) (clock k₀) ∘ π₀) (l++b) := by
  obtain ⟨hs,ht,h₀,hq,hr⟩ := h
  have h₁ : Clear (sites c d₀ k₀) (clock k₀) Y₀ := by
    intro i y hy
    simpa only [sites,batch_iff.mp i.property] using ho i.val y hy
  refine ⟨hs.up,g.next ht,(h₀.up (g.sep k₀) Set.Subset.rfl h₁).weaken
    (clock_strict (Nat.lt_succ_self _)) Set.Subset.rfl,hm.1,?_⟩
  have hh := (g.round hs ht).mark_step hm (ration_nn k₀) (ration_le k₀)
    (V:=restrictTo (batch d₀ k₀) V) (fun i s t => by
      have ht' : 20 ≤ k₀ := (hk i.val).trans_eq (batch_iff.mp i.property)
      simpa only [ration,ite_eq_left ht'] using g.lightAt k₀ i s t)
    (restrictTo (batch d₀ k₀) f₀)
  rw [prior_succ,payment]
  apply JointRun.merge _ (prior_apart d₀ k₀)
  exact hr.append hh (payment_nn _) (by positivity)
    hq.frame (fun _ _ => rfl)
    (fun p hp => patch_member hm.1 (List.mem_append.mpr (Or.inr hp)) _)
    (zone_inc A subset_union_left) (still_inc A subset_union_left) (hs.total g)

theorem Waves.marked (g : Waves A a c d₀ V) (hk : ∀ i, 20 ≤ d₀ i)
    (ho : Outlying c d₀ Y₀) (f : I → T₀ → ℝ) (k : ℕ) :
    ∃ S Z₁ π₀ l, MarkedTrack A c d₀ Y₀ V f k S Z₁ π₀ l := by
  induction k with
  | zero => exact ⟨_,_,_,_,marked_zero ..⟩
  | succ k ih =>
    obtain ⟨_,_,_,_,h⟩ := ih
    obtain ⟨b,hb⟩ := march h.2.2.2.1 (sites c d₀ k) (rad (clock k))
    exact ⟨_,_,_,_,h.next g hk ho hb⟩

end Exciton.Boreas
