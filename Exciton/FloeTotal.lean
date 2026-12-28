module

public import Exciton.FloeDrop

/-! Sum all branches and windings after the source comparison and descend to the cosine integral. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Real Solis
variable {B : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {M : List (Packet N)} {p : Wind N}
    {φ ψ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C₀ : ℝ → ℝ}

theorem final_canonical (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (h : Final B (lastStage N) D R M)
    (hφ : Extended Φ φ ψ C₀)
    (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4) :
    orbitMass A Λ φ M p + orbitMass A Λ φ M (-p) ≤
      fallFactor (‖whole A N p‖^2) * orbitMass A Λ φ M 0 := by
  obtain ⟨F,L,hr,hf⟩ := to_ready hd ha hc hw h
  obtain ⟨i,_,_⟩ := axes hd
  obtain ⟨c,e,hs⟩ := hr.suite hd ha hc hw i
  have hh (p : Wind N) : orbitMass A Λ φ M p = orbitMass A Λ φ (L++F.map Prod.snd) p :=
    hf _ (orbit_restricted A Λ (shell φ) p)
  rw [hh p,hh (-p),hh 0]
  exact hr.canonical hc hb hs hφ (fun _ x _ => hp x (mem_univ _)) hn

theorem mixture_canonical (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (h : Mixture (Final B (lastStage N) D R) M)
    (hφ : Extended Φ φ ψ C₀)
    (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4) :
    orbitMass A Λ φ M p + orbitMass A Λ φ M (-p) ≤
      fallFactor (‖whole A N p‖^2) * orbitMass A Λ φ M 0 := by
  let u := orbitTest A Λ (shell φ)
  let k := fallFactor (‖whole A N p‖^2)
  have hu (L) (w : Final B (lastStage N) D R L) :=
    final_canonical hd ha hc hb hw w hφ hp hn
  have hh' := h.bound (fun x => (0:ℝ) - 1*(u p x + u (-p) x)) (u 0) (-k) 0
  have hz (S : List (Packet N)) (v : Raw N) : readout S (fun _ => 0) v = 0 := by
    induction S generalizing v with
    | nil => rfl
    | cons P S ih => simp [readout,triSum,ih]
  simp only [readout_sub _ (fun _ => 0) (fun x => u p x + u (-p) x) 1,readout_add,hz] at hh'
  simp only [zero_sub,neg_mul,one_mul,neg_le_neg_iff] at hh'
  exact hh' hu


section
variable {U : Type} (d : Palette N U D R)

theorem Palette.canonical (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : Extended Φ φ ψ C₀) (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4)
    (hz : Summable (drawIntegrand d A Λ φ 0)) (hu : Summable (drawIntegrand d A Λ φ p))
    (hv : Summable (drawIntegrand d A Λ φ (-p))) :
    (∑' a, drawIntegrand d A Λ φ p a) + (∑' a, drawIntegrand d A Λ φ (-p) a) ≤
      fallFactor (‖whole A N p‖^2) * ∑' a, drawIntegrand d A Λ φ 0 a := by
  refine d.compare (B:=B) ?_ hz hu hv
  intro L hg hl
  rw [readout_slope,readout_add,sub_nonneg]
  exact mixture_canonical hd ha hc hb hw
    (decompose ha.dim hc.start (last_covers N) hg hl) hφ hp hn

end

section
variable {C : Type} [Fintype C] (d : Ink ι C D R)

theorem Ink.canonical (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : Extended Φ φ ψ C₀) (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4)
    (hz : Summable (d.term A Λ φ 0)) (hu : Summable (d.term A Λ φ p))
    (hv : Summable (d.term A Λ φ (-p))) :
    d.massAt A Λ φ p + d.massAt A Λ φ (-p) ≤
      fallFactor (‖whole A N p‖^2) * d.massAt A Λ φ 0 := by
  let g := drawIntegrand (d.palette N ha.dim) A Λ φ
  let e := components N C
  have hs (q : Wind N) (h : Summable (d.term A Λ φ q)) : Summable (g q) := by
    apply e.summable_iff.mp
    rwa [show g q ∘ e = _ from d.expansion ha.dim A Λ φ q]
  have ht (q : Wind N) : d.massAt A Λ φ q = ∑' a, g q a := by
    rw [Ink.massAt,← d.expansion ha.dim A Λ φ q]
    exact e.tsum_eq (g q)
  rw [ht p,ht (-p),ht 0]
  exact (d.palette N ha.dim).canonical hd ha hc hb hw hφ hp hn (hs _ hz) (hs _ hu) (hs _ hv)

theorem Ink.angle_canonical {F₀ F₁ F₂ : Pinned N ℝ → ℝ}
    (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : Extended Φ φ ψ C₀) (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4)
    (hz : d.edgeSum A Λ φ 0 F₀) (hu : d.edgeSum A Λ φ p F₁)
    (hv : d.edgeSum A Λ φ (-p) F₂) :
    (∫ t in cube (Free N), F₁ t) + (∫ t in cube (Free N), F₂ t) ≤
      fallFactor (‖whole A N p‖^2) * (∫ t in cube (Free N), F₀ t) := by
  have hj : Continuous φ := hφ.least.1
  have h₀ := d.angle_sum hj hz
  have h₁ := d.angle_sum hj hu
  have h₂ := d.angle_sum hj hv
  rw [← h₀.tsum_eq,← h₁.tsum_eq,← h₂.tsum_eq]
  exact d.canonical hd ha hc hb hw hφ hp hn h₀.summable h₁.summable h₂.summable

end

variable {Q : ι → Arc} {W : (Point N → ι → ℝ) → ℝ} {c : ι → ℝ}

theorem Tuning.cosine_canonical (h : Tuning Q A D R Λ)
    (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hr : repeats Q W) (hW : Continuous W)
    (hφ : Extended Φ (liftedFee Q W) ψ C₀)
    (hn : (Fintype.card (Point N):ℝ) * (∑ i, (c i)^2) ≤ (1/4:ℝ)^2) :
    angleMass Q W c + angleMass Q W (-c) ≤
      fallFactor ((Fintype.card (Point N):ℝ) * (∑ i, (c i)^2)) * angleMass Q W 0 := by
  have h₀ := h.for_angles hr hW 0
  have h₂ := h.for_angles hr hW (-c)
  rw [flat_zero] at h₀
  have hn' : ‖whole A N (flat N c)‖ ≤ 1/4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rwa [flat_whole,flat_norm]
  have hf : flat N (-c) = -flat N c := by
    apply wind_ext
    rintro (i|i) x <;> simp [col,flat,pack]
  rw [hf] at h₂
  have ht := h.ink.angle_canonical hd ha hc hb hw hφ (fun _ _ => flat_closed ..) hn'
    h₀ (h.for_angles hr hW c) h₂
  rw [flat_whole,flat_norm] at ht
  exact ht


end Exciton.Boreas.Vortex
