module

public import Exciton.VortSuite

/-! Integer edge representatives for every frozen packet in three dimensions. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}
variable {F G H : List (ℕ × Packet N)} {L M : List (Packet N)} {Q : Packet N}
    {f : Raw N → ℝ} {v : Raw N} {q : Faces N}

variable {c : Row F → Point N} {e : Row F → Edges N}


theorem Good.steel (h : Good B n D R P) (hd : Fintype.card ι = 3) (ha : Coeff A)
    (hc : Cold B D R Λ) (hr : P.ready B n) (hq : Cycle P.val.1)
    (hw : regular N) (hs : n < lastStage N) :
    ∃ (o : Point N) (u : Lines N), o ∈ P.sites ∧ represents P.val.1 (castLines u) ∧
      ∀ s t, Light o (clock (generation n)) (limit (generation n))
        (signed (lift A Λ (castLines u) P.val.2) s - signed (lift A Λ (castLines u) P.val.2) t) := by
  obtain ⟨o,ho⟩ := (h.history.account ha.dim hc.start).nonempty
  have hm := mass_radius hr.1 hc.late
  have hf : fits N (10*2^(3*n)) := hw.fits hs (hc.late.trans hr.1.1)
  obtain ⟨u,hu⟩ := three_local hd (hf.mono (by omega)) h.history.card h.cover hq
  have hz := hu.boxed hm (h.radius ha.dim hc.late hr ho)
  have ht : cost (castLines u) univ ≤ budget P.mass (3*n) :=
    (hu.cost_le hd.le h.history.card (show mag P.val.1 ≤ P.mass by rw [h.exact_mass]; omega)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  exact ⟨o,u,ho,hu.exact_curl ▸ represents.int u,signed_light (time_room (hc.late.trans hr.1.1))
    (h.held ha hc.late hr ho hz _) (h.norm_lift ha hc hr ht)⟩

theorem Ready.steel (h : Ready B D R F L) (hd : Fintype.card ι = 3)
    (ha : Coeff A) (hc : Cold B D R Λ) (hw : regular N) (a : ι) :
    ∃ (c : Row F → Point N) (u : Row F → Lines N), Suite A Λ a F c (fun i => castLines (u i)) := by
  have hh (i : Row F) := F.get_mem i
  have hu (i : Row F) := (h.frozen.good _ (hh i)).steel hd ha hc
    (h.frozen.ready _ (hh i)) (h.closed _ (hh i)) hw (h.frozen.early _ (hh i))
  choose c e hi he ht using hu
  refine ⟨c,e,hi,he,ha,?_,?_,ht,?_⟩
  · intro i
    have hx := h.frozen.stage hc i
    have hs := hw.reserve hx.2 a
    unfold genAt
    have := outer_radius hx.1
    omega
  · intro i j hn hj
    exact h.frozen.clearance hc hn hj (hi i) (hi j)
  intro i j hj t
  refine signed_zone ((h.frozen.good _ (hh j)).zone_lift (he j).realizes ?_ A Λ) t
  exact fun _ hy => h.frozen.away hc hj (hi i) hy


end Exciton.Boreas.Vortex
