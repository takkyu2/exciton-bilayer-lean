module

public import Exciton.VortCutoff

/-! A volume-independent threshold for all of the marked cosine conditions. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

variable {Q : ι → Arc} {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open Filter
variable {d k : ℝ} {K : ι → ℝ}

structure CoolingData (K : ι → ℝ) where
  arcs : ι → Arc
  stop : ℕ
  D : ℝ
  R : ℝ
  Λ : ℝ
  axes : ι → ℝ
  tuned : Tuning arcs axes D R Λ
  low : Cold stop D R Λ
  ratios : Coeff axes
  room : ∀ i, 10^21 ≤ (arcs i).depth
  root : ∀ i, (arcs i).scale = √(K i)

theorem Arc.power (q : Arc) : q.scale = q.depth^8 := q.data.power

theorem Arc.positive (q : Arc) : 0 < q.scale := q.data.mesh.pos

theorem Arc.slope_pos (q : Arc) : 0 < Solis.period q.scale :=
  Solis.period_pos q.positive

omit [DecidableEq ι] [Fintype ι] in
theorem sqrt_ratio (hs : ∀ i, (Q i).scale = √(K i)) (hk : ∀ i, 0 ≤ K i)
    (hr : ∀ i j, K i ≤ 40000000*K j) (i j : ι) :
    Solis.period (Q i).scale ≤ 10000 * Solis.period (Q j).scale := by
  rw [Solis.period,Solis.period,mul_left_comm (10000:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hs,hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (hk i),Real.sq_sqrt (hk j)]
  linarith only [hk j,hr i j]

omit [DecidableEq ι] in
theorem arrange (hd : 2 ≤ Fintype.card ι) (hu : Fintype.card ι ≤ 3)
    (hp : ∀ i, 10^21 ≤ (Q i).depth) (hs : ∀ i, (Q i).scale = √(K i))
    (hk : ∀ i, 0 ≤ K i) (hr : ∀ i j, K i ≤ 40000000*K j) : Nonempty (CoolingData K) := by
  have hi : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,hmin⟩ := exists_min_image univ (fun j => (Q j).depth) univ_nonempty
  let Λ := Solis.period (Q i).scale
  have hl : 0 < Λ := (Q i).slope_pos
  obtain ⟨n,hc,he⟩ := choose_offset (hp i)
  rw [← (Q i).power] at hc
  let A := fun j => Solis.period (Q j).scale / Λ
  have h₁ (j) : 1 ≤ A j := by
    unfold A
    rw [one_le_div hl]
    unfold Λ Solis.period
    rw [(Q i).power,(Q j).power]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Q i).data.dpos.le
      (hmin j (mem_univ _)) 8) (by positivity)
  exact ⟨⟨Q,cutoff n,penalty n,10000*Λ,Λ,A,⟨hu,fun j =>
    (div_mul_cancel₀ _ hl.ne').symm,fun j => sqrt_ratio hs hk hr j i,
    fun j => he.trans (by linarith only [hmin j (mem_univ _)])⟩,
    hc,⟨hu,h₁,fun j => (div_le_iff₀ hl).mpr (sqrt_ratio hs hk hr j i)⟩,hp,hs⟩⟩

theorem freezing : ∃ k : ℝ, 1 ≤ k ∧ ∀ {ι : Type} [Fintype ι],
    2 ≤ Fintype.card ι → Fintype.card ι ≤ 3 → ∀ K : ι → ℝ,
    (∀ i, k ≤ K i) → (∀ i j, K i ≤ 40000000*K j) → Nonempty (CoolingData K) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Solis.ready (10^21))
  refine ⟨max 1 k,le_max_left ..,fun {_} _ hd hu K hh hr => ?_⟩
  have hp (i) : ∃ q : Arc, 10^21 ≤ q.depth ∧ q.scale = √(K i) := by
    obtain ⟨d,n,h,h₁,h₂⟩ := hk (K i) ((le_max_right ..).trans (hh i))
    exact ⟨⟨√(K i),h,n,d,h₂⟩,h₁,rfl⟩
  choose Q hQ hL using hp
  exact arrange hd hu hQ hL (fun i => zero_le_one.trans ((le_max_left ..).trans (hh i))) hr

end Exciton.Boreas.Vortex
