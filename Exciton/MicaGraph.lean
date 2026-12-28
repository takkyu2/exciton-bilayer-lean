module

public import Exciton.MicaChord

/-! The weighted estimate also controls the gradient of a posterior expectation. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable [FiniteDimensional ℝ E]
variable {P : ℝ → E} {T : E →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
theorem gap_duo {b j : ℝ → ℝ} {G : ℝ → E}
    (hm : StrictMono b) (P : ℝ → E)
    (hs : ∀ s t, s < t → let u := (j t-j s)/(b t-b s)
      0 ≤ K + T ((t-s)⁻¹ • ((P t-u • G t)-(P s-u • G s)))) (s t : ℝ) :
    duo j (fun r => T (G r)) s t ≤ duo b (fun r => T (P r)+r*K) s t := by
  have go (s t : ℝ) (hst : s < t) :
      duo j (fun r => T (G r)) s t ≤ duo b (fun r => T (P r)+r*K) s t := by
    have he := hs s t hst
    simp only [map_smul,map_sub,smul_eq_mul] at he
    have hp := sub_pos.mpr hst
    have hq := sub_pos.mpr (hm hst)
    field_simp at he
    unfold duo
    linarith only [he]
  rcases lt_trichotomy s t with h|rfl|h
  · exact go s t h
  · simp [duo]
  have hh := go t s h
  unfold duo at hh ⊢
  linarith only [hh]

theorem Mild.aug_graph (j : Mild f g H D a) (hg : Quiet g) (hr : Traced r b)
    (hb : Fits W (B+ray a) d) (hb' : Fits W B d)
    (h₁ : ∀ z, Graph W (B+ray a) (augment H b z) 0 d c) (x : E) :
    Graph W B (augment (response j) (relay f g a r b) x) 0 d c := by
  refine margin_nonneg.mpr fun y => ?_
  rw [sub_zero]
  have hh := j.joint hg hr y
  let v := augment (response j) (relay f g a r b) x y
  let T := tangent W B d y v
  let K := margin W B d c y v - T v
  obtain ⟨D',hD,hD'⟩ := hh.grad.limit
  obtain ⟨P,hP,hp⟩ := primitive_bounded (hh.grad.cont x a) hD (fun _ => hD' _)
  have hq := j.post_tail x
  have h₃ (s t : ℝ) (hst : s < t) :
      let u := (joined g r y (x+t • a)-joined g r y (x+s • a))/(tally g a x t-tally g a x s)
      0 ≤ K + T ((t-s)⁻¹ • ((P t-u • g (x+t • a))-(P s-u • g (x+s • a)))) := by
    intro u
    let q := (t-s)⁻¹ • ((P t-u • g (x+t • a))-(P s-u • g (x+s • a)))
    have hu := (j.aug_chord x y hh hb h₁ hp hst).trans (hb'.support y v q)
    change 0 ≤ margin W B d c y v + T (q-v) at hu
    rw [map_sub] at hu
    change 0 ≤ K+T q
    unfold K
    linarith only [hu]
  have hv : 0 ≤ K + T v := by
    unfold v augment
    rw [← j.joint_relay hg hr,j.relay_formula hg hh]
    exact (j.tilted x).bound (hq.joint (Slow.param.plus ((j.slow x a).test (dot a))) (hP.test T))
      (hq.joint (hh.val.slow x a) ((hg.slow x a).test T))
      (hq.integrable ((hh.grad.slow x a).test T)) (fun t => linear_deriv (hp t) T)
      (gap_duo (j.tally_mono x) P h₃)
  unfold K at hv
  rwa [sub_add_cancel] at hv

end Exciton.Glaze
