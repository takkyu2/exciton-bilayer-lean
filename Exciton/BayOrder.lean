module

public import Exciton.PortGroup
public import Exciton.BayCover

/-! Each active pair is consistently directed by every microscopic bond realizing it. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

abbrev BayEdge (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] := Tile.Light (plan h hu hw d) N

abbrev routes (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] := Tile.loose (plan h hu hw d) N

abbrev BayPair (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] :=
  Embed.Pairs (building h hu hw N).label (routes h hu hw N)

abbrev station (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] :=
  (Tile.external (plan h hu hw d) N).directGraph

abbrev assign (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] :=
  Embed.group (building h hu hw N).label (routes h hu hw N)

variable {j₂ : BayPair h hu hw N} {g₀ : BayEdge h hu hw N} {hN : ∀ i, 3 ≤ N i}

theorem realizes (hne : a₂ ≠ a₃) :
    Along h hu hw a₂ a₃ ↔ ∃ e : BayEdge h hu hw N,
      (building h hu hw N).label e.val.1 = a₂ ∧ (building h hu hw N).label (tip e.val) = a₃ := by
  let D := building h hu hw N
  constructor
  · rintro ⟨x,y,i,hi⟩
    have he : D.label (tip ((D.piece a₂).p x,i)) = a₃ := by rw [show tip ((D.piece a₂).p x,i) = (D.piece a₃).p y from hi,D.label_p]
    exact ⟨⟨((D.piece a₂).p x,i),fun hh => hne
      ((D.label_p a₂ x).symm.trans (hh.symm.trans he))⟩,D.label_p a₂ x,he⟩
  rintro ⟨e,ha,hc⟩
  obtain ⟨x,hx⟩ := (D.range a₂ _).mpr ha
  obtain ⟨y,hy⟩ := (D.range a₃ _).mpr hc
  exact ⟨x,y,e.val.2,by rw [hx,hy]⟩

def parcel (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (v : Channel s r N) : BayPair h hu hw N :=
  ⟨{target v,source v},by
    obtain ⟨e,ha,hc⟩ := (realizes (distinct_channel h hN v)).mp (reaches h hu hw v)
    exact mem_image.mpr ⟨e,mem_univ _,by rw [← ha,← hc]; rfl⟩⟩

theorem one_way (hN : ∀ i, 3 ≤ N i) (v : Channel s r N)
    (he : assign h hu hw N g₀ = parcel h hu hw hN v) :
    (building h hu hw N).label g₀.val.1 = source v ∧
    (building h hu hw N).label (tip g₀.val) = target v := by
  let D := building h hu hw N
  have hm : D.label (tip g₀.val) ∈ ({target v,source v} : Finset (Place s r N)) ∧
      D.label g₀.val.1 ∈ ({target v,source v} : Finset (Place s r N)) := by
    change D.label _ ∈ (parcel h hu hw hN v).val ∧ D.label _ ∈ (parcel h hu hw hN v).val
    rw [← he]
    exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_singleton_self _)⟩
  simp only [mem_insert,mem_singleton] at hm
  obtain ⟨ha|ha,hb|hb⟩ := hm
  · exact (g₀.property (ha.trans hb.symm)).elim
  · exact ⟨hb,ha⟩
  · obtain ⟨v',hs,ht⟩ := covered (mobile_both v).2 (mobile_both v).1
      (distinct_channel h hN v).symm ((realizes (distinct_channel h hN v).symm).mpr ⟨g₀,hb,ha⟩)
    exact (channel_direct h hN hs ht).elim
  exact (g₀.property (ha.trans hb.symm)).elim

end Atlas

end Exciton
