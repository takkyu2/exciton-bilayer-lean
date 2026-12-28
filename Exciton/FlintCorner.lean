module

public import Exciton.FlintSupport

/-! Preservation of the extended response inequality by a Gaussian real integral. -/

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

variable {k : E → ℝ} {b' : E → E}

variable [FiniteDimensional ℝ E]

theorem Mild.corner (j : Mild f g H D a) (hg : Quiet g) (hr : Traced r b) (hh : Traced h b')
    (hk : Quiet k) (hb : Fits W (B+ray a) d) (hb' : Fits W B d)
    (h₁ : Cornered W (B+ray a) d c H b b' k) :
    Cornered W B d c (response j) (relay f g a r b) (relay f g a h b') (adjust f a r h k) := by
  intro x y
  have hj := j.joint hg hr y
  have ht : Quiet (joined b' k y) := (hh.grad.test y).plus hk
  let v := augment (response j) (relay f g a r b) x y
  let T := tangent W B d y v
  let K := margin W B d c y v - T v
  obtain ⟨D',hD,hD'⟩ := hj.grad.limit
  obtain ⟨P,hP,hp⟩ := primitive_bounded (hj.grad.cont x a) hD (fun _ => hD' _)
  obtain ⟨C',hC,hC'⟩ := ht.limit
  obtain ⟨F,hF,hf⟩ := primitive_bounded (ht.cont x a) hC (fun _ => hC' _)
  have hq := j.post_tail x
  have h₃ (s t : ℝ) (hst : s < t) :
      let u := (joined g r y (x+t • a)-joined g r y (x+s • a))/(tally g a x t-tally g a x s)
      0 ≤ K + (LinearMap.id (R:=ℝ) (M:=ℝ)) ((t-s)⁻¹ •
        ((T (P t)+F t-u • (T (g (x+t • a))+h (x+t • a)))-
          (T (P s)+F s-u • (T (g (x+s • a))+h (x+s • a))))) := by
    intro u
    let q := (t-s)⁻¹ • ((P t-u • g (x+t • a))-(P s-u • g (x+s • a)))
    have hu := j.corner_chord x y hj hb hh h₁ hp hf hst
    have hw := hb'.support (c:=c) y v q
    change margin W B d c y q ≤ margin W B d c y v + T (q-v) at hw
    rw [map_sub] at hw
    change 0 ≤ margin W B d c y q + (t-s)⁻¹*((F t-u*h (x+t • a))-(F s-u*h (x+s • a))) at hu
    unfold K
    simp only [LinearMap.id_apply,smul_eq_mul]
    have hz := hu.trans (add_le_add_left hw _)
    simp only [q,map_smul,map_sub,smul_eq_mul] at hz
    linarith only [hz]
  have hv : 0 ≤ K + (T v + joined (relay f g a h b') (adjust f a r h k) y x) := by
    unfold v
    rw [j.adjust_support hg hr hh hk]
    exact (j.tilted x).bound
      (hq.joint (Slow.param.plus ((j.slow x a).test (dot a))) ((hP.test T).plus hF))
      (hq.joint (hj.val.slow x a) (((hg.slow x a).test T).plus (hh.val.slow x a)))
      (hq.integrable (((hj.grad.slow x a).test T).plus (ht.slow x a)))
      (fun t => (linear_deriv (hp t) T).fun_add (hf t))
      (gap_duo (G:=fun t => T (g (x+t • a))+h (x+t • a))
        (T:=LinearMap.id) (j.tally_mono x) (fun t => T (P t)+F t) h₃)
  unfold K v at hv
  linarith only [hv]

end Exciton.Glaze
