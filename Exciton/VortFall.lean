module

public import Exciton.VortMatch

/-! An inequality in one common set of coordinates for all branches and all seed inputs. -/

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

variable {J : Type} [Fintype J] {a : ι}

open Real

open Glaze MeasureTheory
variable {φ : Wind N → ℝ} {α : ℝ} {p : Wind N} {l₀ : List (Wind N)} {T : Tail L J}


def orbitMass (A : ι → ℝ) (Λ : ℝ) (φ : Wind N → ℝ) (M : List (Packet N)) (p : Wind N) :=
  readout M (orbitTest A Λ (shell φ) p) 0

theorem Ready.fall (h : Ready B D R F L) (hc : Cold B D R Λ) (hb : broad N)
    (hs : Suite A Λ a F c e)
    (hφ : MildField φ α) (he : α ≤ 1/64) (hev : ∀ p, φ (-p) = φ p)
    (hp : Admissible A c (genAt F) p) (hn : ‖whole A N p‖ ≤ 1/4) :
    orbitMass A Λ φ (L++F.map Prod.snd) p + orbitMass A Λ φ (L++F.map Prod.snd) (-p) ≤
      (2-‖whole A N p‖^2/8) * orbitMass A Λ φ (L++F.map Prod.snd) 0 := by
  obtain ⟨J,hJ,⟨T⟩⟩ := h.tail
  obtain ⟨l,hl,hu,hh⟩ := h.loss hc hb hs T hφ he hev
  obtain ⟨d,hd,hd'⟩ := hs.mass T hl hc.positive hφ he
  have hq := hh p hp hn
  rw [hd' p (hu _ hp),hd' (-p) (hu _ hp.neg),hd' 0 (hu _ (admissible_zero A c (genAt F))),
    ← mul_add,mul_left_comm _ d] at hq
  exact le_of_mul_le_mul_left hq hd

theorem final_fall (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (h : Final B (lastStage N) D R M)
    (hφ : MildField φ α) (he : α ≤ 1/64) (hev : ∀ p, φ (-p) = φ p)
    (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4) :
    orbitMass A Λ φ M p + orbitMass A Λ φ M (-p) ≤
      (2-‖whole A N p‖^2/8) * orbitMass A Λ φ M 0 := by
  obtain ⟨F,L,hr,hf⟩ := to_ready hd ha hc hw h
  obtain ⟨i,_,_⟩ := axes hd
  obtain ⟨c,e,hs⟩ := hr.suite hd ha hc hw i
  have hh (p : Wind N) : orbitMass A Λ φ M p = orbitMass A Λ φ (L++F.map Prod.snd) p :=
    hf _ (orbit_restricted A Λ (shell φ) p)
  rw [hh p,hh (-p),hh 0]
  exact hr.fall hc hb hs hφ he hev (fun _ x _ => hp x (mem_univ _)) hn

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem readout_add (L : List (Packet N)) (f g : Raw N → ℝ) (v) :
    readout L (fun x => f x + g x) v = readout L f v + readout L g v := by
  induction L generalizing v with
  | nil => rfl
  | cons P L ih =>
    simp only [readout,triSum,ih]
    ring

theorem mixture_fall (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (h : Mixture (Final B (lastStage N) D R) M)
    (hφ : MildField φ α) (he : α ≤ 1/64) (hev : ∀ p, φ (-p) = φ p)
    (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4) :
    orbitMass A Λ φ M p + orbitMass A Λ φ M (-p) ≤
      (2-‖whole A N p‖^2/8) * orbitMass A Λ φ M 0 := by
  let u := orbitTest A Λ (shell φ)
  let k := 2-‖whole A N p‖^2/8
  have hu (L) (w : Final B (lastStage N) D R L) :=
    final_fall hd ha hc hb hw w hφ he hev hp hn
  have hh' := h.bound (fun x => (0:ℝ) - 1*(u p x + u (-p) x)) (u 0) (-k) 0
  have hz (S : List (Packet N)) (v : Raw N) : readout S (fun _ => 0) v = 0 := by
    induction S generalizing v with
    | nil => rfl
    | cons P S ih => simp [readout,triSum,ih]
  simp only [readout_sub _ (fun _ => 0) (fun x => u p x + u (-p) x) 1,readout_add,hz] at hh'
  simp only [zero_sub,neg_mul,one_mul,neg_le_neg_iff] at hh'
  exact hh' hu

end Exciton.Boreas.Vortex
