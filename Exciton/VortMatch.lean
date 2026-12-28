module

public import Exciton.VortExchange

/-! The same anchored integral for every term of an entire branch. -/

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


theorem common_shell (h : Patch A univ l₀) (ha : Coeff A) (hΛ : 0 < Λ)
    (hφ : MildField φ α) (he : α ≤ 1/64) :
    Admits l₀ (shell φ) ∧ ∃ d : ℝ, 0 < d ∧
      ∀ p, pool l₀ (shell φ) p = d * anchored A Λ (shell φ) p := by
  obtain ⟨g,H,hj,_⟩ := hφ
  have hu := (h.frame.resolve hj (by linarith)).1
  obtain ⟨d,hd,hh⟩ := common_integral h ha hΛ
  have hm : Measurable (shell φ) := by
    have hc := jet_cont hj
    exact (show Continuous (shell φ) by unfold shell; fun_prop).measurable
  exact ⟨hu,d,hd,hh _ hu hm (fun _ => (exp_pos _).le)⟩

theorem Suite.mass (hs : Suite A Λ a F c e) (T : Tail L J)
    (h : Patch A univ l₀) (hΛ : 0 < Λ) (hφ : MildField φ α) (he : α ≤ 1/64) :
    ∃ d : ℝ, 0 < d ∧ ∀ p, Summable (branch A Λ F e T l₀ φ p) →
      (∑' z, branch A Λ F e T l₀ φ p z) =
      d * readout (L++F.map Prod.snd) (orbitTest A Λ (shell φ) p) 0 := by
  obtain ⟨hm,d,hd,hh⟩ := common_shell h hs.waves.coef hΛ hφ he
  refine ⟨d,hd,fun p hp => ?_⟩
  let V := Bath.total (shifts A Λ F e)
  let b := Bath.total (fees F)
  let g j σ k := anchored A Λ (shell φ) ((T.field A Λ j + V σ)+winding A N Λ k+p)
  have hn (j σ k) : 0 ≤ g j σ k := anchored_nn (fun _ => (exp_pos _).le) _
  have hu (j k) : branch A Λ F e T l₀ φ p (j,k) =
      exp (T.fee j) * ∑ σ, exp (-b σ) * (d * g j σ k) := by
    rw [branch,fullMass,(hm.fields V b).2]
    refine congrArg (_ * ·) (sum_congr rfl fun σ _ => ?_)
    rw [hh]
    unfold lattice g
    simp only
    congr 3
    abel
  rw [exchange_exp hp g hn hd T.fee b hu,T.read]
  refine congrArg (d*·) (sum_congr rfl fun j _ => congrArg (exp (T.fee j)*·)
    (sum_congr rfl fun σ _ => ?_))
  rw [(hs.lifts T j σ).orbit]
  rfl

end Exciton.Boreas.Vortex
