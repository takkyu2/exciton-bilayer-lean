module

public import Exciton.MicaRead

/-! A real-density calculation shared by every permitted observation. -/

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

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}
    {S T S' T' : Submodule ℝ E} {I J : Type} [Fintype I] [Fintype J]
    {q : I → E} {k : I → ℝ} {q' : J → E} {k' : J → ℝ}

def JointRun (Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (B C : E →ₗ[ℝ] E) (S T : Submodule ℝ E) (l : List E) (q : I → E) (k : I → ℝ) (u : ℝ) :=
  ∀ f g H d, Base Ω f g H d → d+u ≤ 1/16 →
    ∃ f' g' H', Base Ω' f' g' H' (d+u) ∧
      (∀ x ∈ S, pool l (addFields q k (shell f ∘ B)) x = shell f' (C x)) ∧
      ∀ z ∈ T, ∀ K r, Recorded Ω H d z K r →
        ∃ r', Recorded Ω' H' (d+u) z K r' ∧
        ∀ x ∈ S, pool l (addFields q k (observed f r ∘ B)) x = observed f' r' (C x)

theorem joint_nil (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (B : E →ₗ[ℝ] E) (S T : Submodule ℝ E) :
    JointRun Ω Ω B B S T [] (fun _ : Unit => 0) (fun _ => 0) 0 := by
  intro f g H d hf _
  exact ⟨f,g,H,by simpa only [add_zero] using hf,fun x _ => by simp [pool,addFields],
    fun z _ K r hr => ⟨r,by simpa only [add_zero] using hr,fun x _ => by simp [pool,addFields]⟩⟩

theorem JointRun.append [FiniteDimensional ℝ E]
    (h : JointRun Ω Ω' B C S T l q k u) (h' : JointRun Ω' Ω'' C L S' T' m q' k' v)
    (h₁ : 0 ≤ u) (h₂ : 0 ≤ v) (hl : Frame l) (hb : ∀ a ∈ l, B a = a)
    (hm : ∀ a ∈ m, a ∈ S') (hs : S' ≤ S) (ht : T' ≤ T) (hr : ∀ i, q' i ∈ S) :
    JointRun Ω Ω'' B L S' T' (l++m) (fun ij : I × J => q ij.1 + q' ij.2)
      (fun ij => k ij.1 + k' ij.2) (u+v) := by
  intro f g H d hf hd
  rw [← add_assoc] at hd
  obtain ⟨f',g',H',hf',he,hw⟩ := h f g H d hf (by linarith only [hd,h₂])
  obtain ⟨f'',g'',H'',hf'',he',hw'⟩ := h' f' g' H' _ hf' hd
  have hd₀ : d ≤ 1/16 := by linarith only [hd,h₁,h₂]
  rw [← add_assoc]
  refine ⟨f'',g'',H'',hf'',fun x hx => ?_,fun z hz K r hq => ?_⟩
  · have ha := hf.estimate.admits hd₀ hl hb
    rw [addFields_add,pool_append,((ha.fields q k).1.fields q' k').2,← he' x hx]
    refine pool_eq_on hm (fun y hy => ?_) hx
    exact sum_congr rfl fun i _ => congrArg (Real.exp (-k' i) * ·)
      (he _ (S.add_mem (hs hy) (hr i)))
  obtain ⟨r',hr',hv⟩ := hw z (ht hz) K r hq
  obtain ⟨r'',hr'',hv'⟩ := hw' z hz K r' hr'
  obtain ⟨_,_,h₃,_⟩ := hq
  have ha : Admits l (observed f r ∘ B) := (hl.observe hf.jet hd₀ h₃.val).1.cap hb
  refine ⟨r'',hr'',fun x hx => ?_⟩
  rw [addFields_add,pool_append,((ha.fields q k).1.fields q' k').2,← hv' x hx]
  refine pool_eq_on hm (fun y hy => ?_) hx
  exact sum_congr rfl fun i _ => congrArg (Real.exp (-k' i) * ·)
    (hv _ (S.add_mem (hs hy) (hr i)))

end Exciton.Glaze
