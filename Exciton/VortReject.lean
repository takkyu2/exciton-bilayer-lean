module

public import Exciton.VortLabel

/-! An illegal isolated input contributes zero to every test restricted to integer curls. -/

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


def legal (q : Faces N) := ∃ u : Lines N, curl u = q

def restricted (f : Raw N → ℝ) := ∀ v, ¬legal v.1 → f v = 0

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem legal.cycle (h : legal q) : Cycle q := by
  obtain ⟨u,rfl⟩ := h
  exact curl_cycle u

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem legal.add {p : Faces N} (h : legal q) (h' : legal p) : legal (q+p) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := h'
  exact ⟨_,curl_add u v⟩

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem legal.neg (h : legal q) : legal (-q) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨-u,by ext; simp only [curl,Pi.neg_apply]; abel⟩

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem restricted.read (h : restricted f) (hl : ∀ P ∈ L, legal P.val.1) :
    restricted (readout L f) := by
  induction L with
  | nil => exact h
  | cons P L ih =>
    have hh := ih (fun P hp => hl P (List.mem_cons_of_mem _ hp))
    have hp := hl P (by simp)
    intro v hv
    have he : ¬legal (v+P.val).1 := fun hu => hv (by
      simpa only [Prod.fst_add,add_neg_cancel_right] using hu.add hp.neg)
    have he' : ¬legal (v-P.val).1 := fun hu => hv (by
      simpa only [Prod.fst_sub,sub_add_cancel] using hu.add hp)
    rw [readout,triSum,hh _ hv,hh _ he,hh _ he']
    ring

theorem restrict_cycle (h : legal v.1) (hs : onSites q X)
    (he : ∀ y ∈ collar X 3, v.1 y = q y) : Cycle q := by
  let Y := (collar X 3)ᶜ
  have ha : apart X Y 2 := by
    intro x hx y hy
    exact lt_of_not_ge fun hd => (mem_compl.mp hy) (collar_iff.mpr ⟨x,hx,hd⟩)
  have hp : onSites (v.1-q) Y := by
    intro x hx
    rw [Pi.sub_apply,he x (by simpa [Y] using hx),sub_self]
  exact (show Cycle (q+(v.1-q)) by rw [add_sub_cancel]; exact h.cycle).left hs hp ha

theorem readout_off (h : restricted f) (hs : onSites q X) (hc : ¬Cycle q)
    (hl : ∀ Q ∈ L, ∀ y ∈ collar X 3, Q.val.1 y = 0)
    (he : ∀ y ∈ collar X 3, v.1 y = q y) : readout L f v = 0 := by
  induction L generalizing v with
  | nil => exact h _ fun hh => hc (restrict_cycle hh hs he)
  | cons P L ih =>
    have hh := fun v => @ih v (fun P hp => hl P (List.mem_cons_of_mem _ hp))
    have hp := hl P (by simp)
    have ha : readout L f (v+P.val) = 0 := hh _ fun y hy => by simp [hp y hy,he y hy]
    have hb : readout L f (v-P.val) = 0 := hh _ fun y hy => by simp [hp y hy,he y hy]
    rw [readout,triSum,ha,hb,hh v he]
    ring

theorem drop_bad (h : restricted f) (hs : onSites P.val.1 P.sites)
    (hc : ¬Cycle P.val.1) (hl : ∀ Q ∈ L, apart P.sites Q.sites 2 ∧ onSites Q.val.1 Q.sites) :
    readout (P::L) f 0 = readout L f 0 := by
  have he (Q) (hq : Q ∈ L) (y) (hy : y ∈ collar P.sites 3) : Q.val.1 y = 0 := by
    obtain ⟨x,hx,hd⟩ := collar_iff.mp hy
    exact (hl Q hq).2 y fun hh => ((hl Q hq).1 x hx _ hh).not_ge hd
  have hp := readout_off (v:=P.val) h hs hc he (fun _ _ => rfl)
  have hm := readout_off (v:=-P.val) h hs.neg
    (fun hh => hc (by simpa using hh.neg)) he (fun _ _ => rfl)
  simp [readout,triSum,hp,hm]

end Exciton.Boreas.Vortex
