module

public import Exciton.BayParcel

/-! Entries of the grouped matrix count a directed unit bond once, including on short tori. -/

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

omit [∀ (i : Axis d), NeZero (N i)] [NeZero s] [NeZero r] in
theorem size_ok (h : Wide s r) (hN : ∀ i, 3 ≤ N i) (i : Axis d) :
    3 ≤ side s r i * N i := by
  have := side_len h i
  exact (hN i).trans (Nat.le_mul_of_pos_left _ (by omega))

def table (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (v : Channel s r N) :=
  entries ((building h hu hw N).piece (source v)).p ((building h hu hw N).piece (target v)).p
    (routes h hu hw N) (assign h hu hw N) (parcel h hu hw hN v)

theorem table_entry (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (v : Channel s r N) (x : ((building h hu hw N).piece (source v)).X)
    (y : ((building h hu hw N).piece (target v)).X) :
    table h hu hw hN v x y = if ∃ i : Axis d,
      tip (((building h hu hw N).piece (source v)).p x,i) =
        ((building h hu hw N).piece (target v)).p y then 1 else 0 := by
  classical
  let D := building h hu hw N
  let p := (D.piece (source v)).p x
  let q := (D.piece (target v)).p y
  have ha : D.label p = source v := D.label_p _ _
  have hb : D.label q = target v := D.label_p _ _
  have hh := distinct_channel h hN v
  have ht (e : BayEdge h hu hw N) (he : assign h hu hw N e = parcel h hu hw hN v)
      (hc : connects p q (routes h hu hw N) e) : tip e.val = q ∧ e.val.1 = p := by
    rcases hc with ⟨ha',hb'⟩|hv
    · exact (hh (ha.symm.trans ((congrArg D.label ha'.symm).trans (one_way hN v he).2))).elim
    exact hv
  rw [table,entries,Matrix.of_apply]
  split
  next hx =>
    obtain ⟨i,hi⟩ := hx
    change tip (p,i)=q at hi
    let e : BayEdge h hu hw N := ⟨(p,i),by
      change D.label (tip (p,i)) ≠ D.label p
      rw [hi,ha,hb]; exact hh.symm⟩
    have he : assign h hu hw N e = parcel h hu hw hN v := Subtype.ext (by
      change ({D.label (tip (p,i)),D.label p} : Finset _) = {target v,source v}
      rw [hi,ha,hb])
    rw [sum_eq_single_of_mem e (mem_filter.mpr ⟨mem_univ _,he⟩)]
    · rw [ite_eq_left (show connects p q (routes h hu hw N) e from .inr ⟨hi,rfl⟩)]
      exact Complex.ofReal_one
    intro f hf hfe
    rw [ite_eq_right]
    intro hc
    obtain ⟨hd,hs⟩ := ht f (mem_filter.mp hf).2 hc
    exact hfe (Subtype.ext (Winding.separate (size_ok h hN) (hd.trans hi.symm) hs))
  next hx =>
    rw [sum_eq_zero,Complex.ofReal_zero]
    intro f hf
    rw [ite_eq_right]
    intro hc
    obtain ⟨hd,hs⟩ := ht f (mem_filter.mp hf).2 hc
    exact hx ⟨f.val.2,by change tip (p,_) = q; rw [← hs]; exact hd⟩

end Atlas

end Exciton
