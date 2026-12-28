module

public import Exciton.BayOrder

/-! The mobile contacts of the microscopic grouping are in bijection with the explicit channel list. -/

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

variable {j₂ : BayPair h hu hw N} {g₀ : BayEdge h hu hw N} {hN : ∀ i, 3 ≤ N i}

theorem assignment (i : BayPair h hu hw N) : assign h hu hw N (exampleEdge i) = i :=
  Subtype.ext (represented i).choose_spec

theorem stations (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (v : Channel s r N) :
    (station h hu hw N).l (parcel h hu hw hN v) = source v ∧
    (station h hu hw N).r (parcel h hu hw hN v) = target v :=
  one_way hN v (assignment _)

theorem parcel_unique (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i) :
    Function.Injective (parcel h hu hw hN) := by
  intro v v' he
  obtain ⟨ha,hb⟩ := stations h hu hw hN v
  rw [he] at ha hb
  exact channel_unique h hN (ha.symm.trans (stations h hu hw hN v').1)
    (hb.symm.trans (stations h hu hw hN v').2)

theorem parcel_all (hN : ∀ i, 3 ≤ N i)
    (ha : mobile ((station h hu hw N).l j₂).1)
    (hb : mobile ((station h hu hw N).r j₂).1) :
    ∃ v, parcel h hu hw hN v = j₂ := by
  have hd := (station h hu hw N).proper j₂
  obtain ⟨v,hs,ht⟩ := covered ha hb hd ((realizes hd).mpr
    ⟨(exampleEdge j₂ : BayEdge h hu hw N),rfl,rfl⟩)
  exact ⟨v,Subtype.ext (by
    change ({target v,source v} : Finset _) = j₂.val
    rw [hs,ht]
    exact (represented j₂).choose_spec)⟩

end Atlas

end Exciton
